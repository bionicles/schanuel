/-
# Turing with dice: randomized, calibrated and average-case deciders

The hunch under test:

> What about a probabilistic / calibrated version — stop the programs that have a significant
> probability of being pathological?

There are three different things "probabilistic" can mean, and they get three different answers.

**1. The decider flips coins (worst case over programs).**
*BUT:* no help at all. For every computable randomized decider there is a program on which it
is right for at most half of its coin flips — no better than guessing
(`randomized_no_better_than_coin`). Randomness can be voted away, so it cannot beat Turing.

**2. The decider outputs a confidence score and we threshold it.**
*BUT:* a threshold turns a score into a yes/no answer, so no threshold separates halting from
looping (`score_cannot_separate`); with two thresholds the uncertain band in between always
contains both halting and looping programs (`score_band_contains_both`); and a "pathology
score" for a decider `H` either lets a pathological program through or flags an innocent one
(`pathology_score_imperfect`).

**3. The programs are random (average case over a distribution of programs).**
*YES, AND:* here probability genuinely wins. For **every** probability distribution on programs
and **every** `ε > 0` there is a computable yes/no decider whose probability of error is below
`ε` (`average_case_decider`). Undecidability is a worst-case phenomenon.
*BUT:* those deciders exist one `ε` at a time. No single algorithm produces them: there is no
computable family that is correct on all programs up to size `k`, for every `k`
(`no_uniform_family`). You can be 99.99% right; you cannot *compute your way* to 100%.
-/
module

public import YesAndBut.Turing.ManyValued
public import Mathlib.Probability.ProbabilityMassFunction.Basic

@[expose] public section

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Denumerable
open scoped ENNReal

namespace YesAndBut

/-! ## 1. Coin-flipping deciders -/

/-- Number of seeds `r < n` on which the randomized decider `H` answers "halts" for `c`,
defined by plain recursion so that it is visibly computable. -/
def yesCount (H : Code → ℕ → Bool) (c : Code) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun r ih => ih + bif H c r then 1 else 0) n

theorem yesCount_eq_card (H : Code → ℕ → Bool) (c : Code) (n : ℕ) :
    yesCount H c n = ((Finset.range n).filter fun r => H c r = true).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : yesCount H c (n + 1) = yesCount H c n + bif H c n then 1 else 0 := rfl
    rw [hstep, ih, Finset.range_add_one, Finset.filter_insert]
    cases h : H c n <;> simp

theorem yesCount_computable {H : Code → ℕ → Bool} (hH : Computable₂ H) {N : Code → ℕ}
    (hN : Computable N) : Computable fun c => yesCount H c (N c) := by
  have hstep : Computable₂ fun (c : Code) (p : ℕ × ℕ) => p.2 + bif H c p.1 then 1 else 0 :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.cond (hH.comp Computable.fst (Computable.fst.comp Computable.snd))
        (Computable.const 1) (Computable.const 0))
  exact Computable.nat_rec hN (Computable.const 0) hstep

open Classical in
/-- **Randomness does not help (worst case).** Let `H c r` be a computable decider that, besides
the program `c`, reads a random seed `r` drawn uniformly from `{0, …, N c - 1}`. Then for some
program the decider is correct on **at most half** of its seeds.

Proof idea: otherwise take a majority vote over all seeds — a deterministic computable
procedure — and you have decided the halting problem. -/
theorem randomized_no_better_than_coin (H : Code → ℕ → Bool) (hH : Computable₂ H)
    (N : Code → ℕ) (hN : Computable N) :
    ∃ c, 2 * ((Finset.range (N c)).filter fun r => (H c r = true ↔ Halts c)).card ≤ N c := by
  by_contra hcon
  push Not at hcon
  -- the majority vote
  refine no_two_valued_decider (fun c => decide (N c < 2 * yesCount H c (N c))) ?_ fun c => ?_
  · have h2 : Computable fun c => 2 * yesCount H c (N c) :=
      Primrec.nat_mul.to_comp.comp (Computable.const 2) (yesCount_computable hH hN)
    exact (Primrec.nat_lt.decide.to_comp.comp hN h2 : _)
  · have hc := hcon c
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range (N c))
      (fun r => H c r = true)
    rw [Finset.card_range] at hsplit
    rw [decide_eq_true_iff, yesCount_eq_card]
    by_cases hh : Halts c
    · simp only [hh, iff_true] at hc
      exact ⟨fun _ => hh, fun _ => hc⟩
    · simp only [hh, iff_false] at hc
      refine ⟨fun h => ?_, fun h => absurd h hh⟩
      omega

/-! ## 2. Confidence scores and thresholds -/

/-- **No threshold on a computable score decides halting.** -/
theorem score_cannot_separate (s : Code → ℕ) (hs : Computable s) (θ : ℕ) :
    ¬ ∀ c, Halts c ↔ θ ≤ s c := fun h =>
  no_two_valued_decider (fun c => decide (θ ≤ s c))
    (Primrec.nat_le.decide.to_comp.comp (Computable.const θ) hs) fun c => by
    rw [decide_eq_true_iff]; exact (h c).symm

/-- **The uncertain band always contains both kinds.** Take any computable confidence score and
two thresholds: at or above `hi` we trust "halts", at or below `lo` we trust "loops", and suppose
those confident calls are never wrong. Then strictly between the thresholds there is a program
that halts *and* a program that loops. Killing the uncertain band kills working programs;
sparing it spares infinite loops. -/
theorem score_band_contains_both (s : Code → ℕ) (hs : Computable s) (lo hi : ℕ)
    (h_hi : ∀ c, hi ≤ s c → Halts c) (h_lo : ∀ c, s c ≤ lo → ¬ Halts c) :
    (∃ c, Halts c ∧ lo < s c ∧ s c < hi) ∧ (∃ c, ¬ Halts c ∧ lo < s c ∧ s c < hi) := by
  let H : Code → Verdict := fun c =>
    bif decide (hi ≤ s c) then Verdict.halts
    else bif decide (s c ≤ lo) then Verdict.loops else Verdict.stop
  have hH : Computable H :=
    Computable.cond (Primrec.nat_le.decide.to_comp.comp (Computable.const hi) hs)
      (Computable.const _)
      (Computable.cond (Primrec.nat_le.decide.to_comp.comp hs (Computable.const lo))
        (Computable.const _) (Computable.const _))
  have hsound : Sound H := by
    intro c
    by_cases a : hi ≤ s c
    · have := h_hi c a
      simp [H, a, this]
    · by_cases b : s c ≤ lo
      · have := h_lo c b
        simp [H, a, b, this]
      · simp [H, a, b]
  have hband : ∀ c, H c = Verdict.stop → lo < s c ∧ s c < hi := by
    intro c hc
    by_cases a : hi ≤ s c
    · simp [H, a] at hc
    · by_cases b : s c ≤ lo
      · simp [H, a, b] at hc
      · omega
  obtain ⟨c₁, h₁, hh₁⟩ := must_stop_a_halter H hH hsound
  obtain ⟨c₂, h₂, hh₂⟩ := must_stop_a_looper H hH hsound
  exact ⟨⟨c₁, hh₁, hband c₁ h₁⟩, ⟨c₂, hh₂, hband c₂ h₂⟩⟩

/-- **A pathology detector is never exact.** Fix a yes/no decider `H`, a computable "how likely is
this program to be one that fools `H`" score, and a kill threshold. Then either some program that
fools `H` scores below the threshold (it slips through, and `H` lies about it), or some program
that `H` handles correctly scores at or above it (an innocent is stopped). -/
theorem pathology_score_imperfect (H : Code → Bool) (hH : Computable H) (s : Code → ℕ)
    (hs : Computable s) (θ : ℕ) :
    (∃ c, WrongOn H c ∧ s c < θ) ∨ (∃ c, ¬ WrongOn H c ∧ θ ≤ s c) := by
  by_contra hcon
  push Not at hcon
  refine wrong_set_undecidable H hH (ComputablePred.computable_iff.2
    ⟨fun c => decide (θ ≤ s c), Primrec.nat_le.decide.to_comp.comp (Computable.const θ) hs,
      funext fun c => propext ?_⟩)
  rw [decide_eq_true_iff]
  constructor
  · intro hw
    by_contra hlt
    exact absurd (hcon.1 c hw) (by omega)
  · intro hle
    by_contra hw
    exact absurd (hcon.2 c hw) (by omega)

/-! ## 3. Random programs: the average case -/

/-- Membership in a fixed finite set of programs is computable (it is a lookup table). -/
theorem mem_finset_primrec (T : Finset Code) : PrimrecPred fun c : Code => c ∈ T := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h : PrimrecPred fun _ : Code => False :=
      ⟨inferInstance, (Primrec.const false).of_eq fun _ => by simp⟩
    exact h.of_eq fun c => by simp
  | insert a T _ ih =>
    exact ((Primrec.eq.comp Primrec.id (Primrec.const a)).or ih).of_eq fun c => by simp

open Classical in
/-- **YES, AND: any finite set of programs is decidable.** For every finite set `S` there is a
computable yes/no decider that is right about every program in `S`. (A lookup table. The
theorem says the table *exists*; it does not say anyone can *find* it.) -/
theorem finite_set_decidable (S : Finset Code) :
    ∃ D : Code → Bool, Computable D ∧ ∀ c ∈ S, (D c = true ↔ Halts c) := by
  refine ⟨fun c => decide (c ∈ S.filter Halts), (mem_finset_primrec _).decide.to_comp, ?_⟩
  intro c hc
  simp [hc]

open Classical in
/-- **YES, AND: halting is decidable with arbitrarily small error probability — against any
distribution of programs.** Let `μ` be *any* probability distribution on programs and `ε > 0`.
Then some computable yes/no decider is wrong only on a set of programs of total probability
less than `ε`.

Reason: all but `ε` of the probability sits on finitely many programs; hard-code the answers
for those. -/
theorem average_case_decider (μ : PMF Code) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ D : Code → Bool, Computable D ∧
      μ.toOuterMeasure {c | ¬ (D c = true ↔ Halts c)} < ε := by
  have htail := ENNReal.tendsto_tsum_compl_atTop_zero (f := μ) (by simp [μ.tsum_coe])
  obtain ⟨S, hS⟩ := ((tendsto_order.1 htail).2 ε hε).exists
  obtain ⟨D, hD, hDS⟩ := finite_set_decidable S
  refine ⟨D, hD, lt_of_le_of_lt ?_ hS⟩
  have hsub : {c | ¬ (D c = true ↔ Halts c)} ⊆ {c | c ∉ S} := fun c hc hcS => hc (hDS c hcS)
  calc μ.toOuterMeasure {c | ¬ (D c = true ↔ Halts c)}
      ≤ μ.toOuterMeasure {c | c ∉ S} := MeasureTheory.OuterMeasure.mono _ hsub
    _ = ∑' b : { x // x ∉ S }, μ b := by
        rw [PMF.toOuterMeasure_apply]
        exact (tsum_subtype {c | c ∉ S} μ).symm

/-- **BUT: the small-error deciders cannot be produced by one algorithm.** Suppose `D k` is a
family of deciders, computable uniformly in `k`, where `D k` is correct on every program of
"size" at most `k` (for any computable notion of size `r`). Impossible: feeding each program
its own size would decide halting outright.

So the lookup tables of `finite_set_decidable` exist for every finite set, yet there is no
computable way to walk up the ladder. -/
theorem no_uniform_family (D : ℕ → Code → Bool) (hD : Computable₂ D) (r : Code → ℕ)
    (hr : Computable r) : ¬ ∀ k c, r c ≤ k → (D k c = true ↔ Halts c) := fun h =>
  no_two_valued_decider (fun c => D (r c) c) (hD.comp hr Computable.id) fun c =>
    h (r c) c le_rfl

end YesAndBut
