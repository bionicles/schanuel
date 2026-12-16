/-
# Estimates of halting, and Chaitin

The question: *why can't we just compute estimates of halting?*

**YES, we can.** Count how many of the first `n` programs have halted within `k` steps. That
number is computable (`haltCountBy_computable`), it never overshoots the truth
(`haltCountBy_le_haltCount`), it only ever improves (`haltCountBy_mono`), and for every `n` it
eventually equals the true count (`haltCountBy_converges`).

**AND** the count is a remarkable compression. Once the estimate equals the true count, every
one of those `n` halting questions is settled (`count_pins_down_halting`): the programs that
have not halted yet never will. One number answers `n` yes/no questions. This is the trick
behind Chaitin's Ω, whose first `n` bits settle halting for all programs of length up to `n`.

**BUT** nobody can compute the error bar.

* The true count is not computable (`haltCount_not_computable`).
* For every computable waiting time, the estimate is still short somewhere
  (`estimate_always_lags`).
* A program that reports the exact count and is never wrong reports it for only finitely many
  `n` (`exact_count_known_finitely_often`).
* A computable ceiling that is never too low meets the truth only finitely often
  (`ceiling_touches_finitely_often`). So from some `n` on, the gap between floor and ceiling
  never closes, at any stage (`error_bar_never_closes`).

Estimates that rise to the truth, with no computable bound on how far they still have to rise:
that is exactly what Chaitin's Ω is.

## Chaitin's incompleteness theorem

The mirror image. The *complexity* of a number is the size of the smallest program that
outputs it. Upper estimates are easy: any program that outputs `x` is a certificate
(`complexity_le`). Almost every number is complex (`finitely_many_simple`, `exists_complex`).
Yet a sound, mechanical proof system can certify "the complexity of `x` exceeds `L`" only for
`L` below a fixed threshold (`chaitin_incompleteness`), and complexity is not computable
(`complexity_not_computable`).

Halting counts can be approached from below, and no computable ceiling closes in on them.
Complexity can be approached from above, and no computable floor closes in on it. In both
cases the estimate is computable and the error bar is not.

## What is and is not formalised here

"Size" of a program is its index in the enumeration of all programs, not its length in bits.
The halting count is a discrete stand-in for Ω: it carries the same information and has the
same one-sided approximability. Chaitin's further theorem, that the binary digits of Ω (for
prefix-free programs) are algorithmically random, is cited and not proved here.
-/
module

public import YesAndBut.Growing
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Denumerable

namespace YesAndBut

/-! ## YES: computable estimates that only improve -/

/-- The **estimate after `k` steps**: how many of the first `n` programs have halted within `k`
steps. Defined by plain recursion so that it is visibly computable. -/
def haltCountBy (k n : ℕ) : ℕ :=
  Nat.rec 0 (fun i ih => ih + bif guess k (ofNat Code i) then 1 else 0) n

open Classical in
/-- The **truth**: how many of the first `n` programs halt at all. -/
noncomputable def haltCount (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => Halts (ofNat Code i)).card

theorem haltCountBy_eq_card (k n : ℕ) :
    haltCountBy k n = ((Finset.range n).filter fun i => guess k (ofNat Code i) = true).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : haltCountBy k (n + 1) =
        haltCountBy k n + bif guess k (ofNat Code n) then 1 else 0 := rfl
    rw [hstep, ih, Finset.range_add_one, Finset.filter_insert]
    cases h : guess k (ofNat Code n) <;> simp

/-- **The estimate is computable**, jointly in the step budget and the number of programs. -/
theorem haltCountBy_computable : Computable₂ haltCountBy := by
  have hstep : Computable₂ fun (p : ℕ × ℕ) (q : ℕ × ℕ) =>
      q.2 + bif guess p.1 (ofNat Code q.1) then 1 else 0 :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.cond (guess_computable.comp (Computable.fst.comp Computable.fst)
        ((Computable.ofNat Code).comp (Computable.fst.comp Computable.snd)))
        (Computable.const 1) (Computable.const 0))
  exact Computable.nat_rec Computable.snd (Computable.const 0) hstep

/-- **The estimate never overshoots.** -/
theorem haltCountBy_le_haltCount (k n : ℕ) : haltCountBy k n ≤ haltCount n := by
  classical
  rw [haltCountBy_eq_card]
  unfold haltCount
  exact Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, guess_sound hi.2⟩

/-- **The estimate only improves** as the step budget grows. -/
theorem haltCountBy_mono {k k' : ℕ} (h : k ≤ k') (n : ℕ) :
    haltCountBy k n ≤ haltCountBy k' n := by
  rw [haltCountBy_eq_card, haltCountBy_eq_card]
  exact Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, guess_mono h hi.2⟩

/-- For any finite batch of programs, a large enough step budget gets all of them right. -/
theorem guess_settles_prefix (n : ℕ) :
    ∃ k₀, ∀ k ≥ k₀, ∀ i < n, (guess k (ofNat Code i) = true ↔ Halts (ofNat Code i)) := by
  induction n with
  | zero => exact ⟨0, fun _ _ i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨k₀, hk₀⟩ := ih
    obtain ⟨k₁, hk₁⟩ := guess_converges (ofNat Code n)
    refine ⟨max k₀ k₁, fun k hk i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact hk₀ k (le_trans (le_max_left _ _) hk) i h
    · exact hk₁ k (le_trans (le_max_right _ _) hk)

/-- **The estimate converges to the truth**, for every `n`. -/
theorem haltCountBy_converges (n : ℕ) : ∃ k₀, ∀ k ≥ k₀, haltCountBy k n = haltCount n := by
  classical
  obtain ⟨k₀, hk₀⟩ := guess_settles_prefix n
  refine ⟨k₀, fun k hk => ?_⟩
  rw [haltCountBy_eq_card]
  unfold haltCount
  congr 1
  exact Finset.filter_congr fun i hi => hk₀ k hk i (Finset.mem_range.1 hi)

/-! ## AND: one number answers `n` questions -/

/-- **The count pins down every answer.** If the `k`-step estimate for the first `n` programs
equals the true count, then among those programs the ones that halt are exactly the ones that
have already halted by step `k`. Whatever is still running will run forever.

This is the compression behind Chaitin's Ω: a single number of about `log n` bits settles `n`
separate halting questions. -/
theorem count_pins_down_halting {k n : ℕ} (h : haltCountBy k n = haltCount n) {i : ℕ}
    (hi : i < n) : Halts (ofNat Code i) ↔ guess k (ofNat Code i) = true := by
  classical
  refine ⟨fun hh => ?_, guess_sound⟩
  have hsub : ((Finset.range n).filter fun i => guess k (ofNat Code i) = true) ⊆
      (Finset.range n).filter fun i => Halts (ofNat Code i) := fun j hj => by
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, guess_sound hj.2⟩
  have hcard : ((Finset.range n).filter fun i => Halts (ofNat Code i)).card ≤
      ((Finset.range n).filter fun i => guess k (ofNat Code i) = true).card := by
    rw [← haltCountBy_eq_card, h]
    unfold haltCount
    exact le_of_eq (by congr)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hmem : i ∈ (Finset.range n).filter fun i => Halts (ofNat Code i) :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hh⟩
  rw [← heq] at hmem
  exact (Finset.mem_filter.1 hmem).2

/-! ## BUT: no computable error bar -/

/-- **A never-wrong counter answers only finitely often.** Let `f` be any program that, on
input `n`, either outputs the true number of halting programs among the first `n`, or gives no
answer. Then `f` answers for only finitely many `n`.

A sound proof system is a special case: search its theorems for one of the form "exactly `v`
of the first `n` programs halt". It follows that such a system determines the count for
finitely many `n` only. Chaitin's theorem that a formal system determines only finitely many
bits of Ω has the same shape.

Reason: counts are cumulative. An exact count at `n` settles halting for every program below
`n`, so answers at infinitely many `n` would decide the halting problem. -/
theorem exact_count_known_finitely_often (f : ℕ →. ℕ) (hf : Partrec f)
    (sound : ∀ n v, v ∈ f n → v = haltCount n) : {n | (f n).Dom}.Finite := by
  by_contra hinf
  have hinf' : {n | (f n).Dom}.Infinite := hinf
  obtain ⟨cf, hcf⟩ := exists_code.1 (Partrec.nat_iff.1 hf)
  -- a decidable test on (n, s, k) and c: "f answers at n > c within s steps, the k-step
  -- estimate has reached that answer, and c has not halted by step k"
  have hQ : ComputablePred fun p : ℕ × Code =>
      encode p.2 < p.1.unpair.1 ∧
      evaln p.1.unpair.2.unpair.1 cf p.1.unpair.1 =
        some (haltCountBy p.1.unpair.2.unpair.2 p.1.unpair.1) ∧
      guess p.1.unpair.2.unpair.2 p.2 = false := by
    have hn : Computable fun p : ℕ × Code => p.1.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp Computable.fst)
    have hs : Computable fun p : ℕ × Code => p.1.unpair.2.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp
        (Computable.snd.comp (Computable.unpair.comp Computable.fst)))
    have hk : Computable fun p : ℕ × Code => p.1.unpair.2.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp
        (Computable.snd.comp (Computable.unpair.comp Computable.fst)))
    have h1 : Computable fun p : ℕ × Code => decide (encode p.2 < p.1.unpair.1) :=
      Primrec.nat_lt.decide.to_comp.comp (Computable.encode.comp Computable.snd) hn
    have hev : Computable fun p : ℕ × Code =>
        evaln p.1.unpair.2.unpair.1 cf p.1.unpair.1 := by
      have h := primrec_evaln.to_comp.comp ((hs.pair (Computable.const cf)).pair hn)
      exact h
    have h2 : Computable fun p : ℕ × Code =>
        decide (evaln p.1.unpair.2.unpair.1 cf p.1.unpair.1 =
          some (haltCountBy p.1.unpair.2.unpair.2 p.1.unpair.1)) :=
      Primrec.eq.decide.to_comp.comp hev
        (Computable.option_some.comp (haltCountBy_computable.comp hk hn))
    have h3 : Computable fun p : ℕ × Code => !guess p.1.unpair.2.unpair.2 p.2 :=
      Primrec.not.to_comp.comp (guess_computable.comp hk Computable.snd)
    refine ComputablePred.computable_iff.2
      ⟨_, Primrec.and.to_comp.comp h1 (Primrec.and.to_comp.comp h2 h3), ?_⟩
    funext p
    simp
  refine looping_not_semidecidable ((re_exists_nat hQ.to_re).of_eq fun c => ⟨?_, fun hc => ?_⟩)
  · rintro ⟨t, hlt, hev, hg⟩ hh
    have hmem : haltCountBy t.unpair.2.unpair.2 t.unpair.1 ∈ f t.unpair.1 := by
      rw [← hcf]
      exact evaln_sound hev
    have hv := sound _ _ hmem
    have hc := (count_pins_down_halting hv hlt).1 (by rwa [ofNat_encode])
    rw [ofNat_encode] at hc
    rw [hc] at hg
    exact Bool.noConfusion hg
  · obtain ⟨n, hn, hlt⟩ := hinf'.exists_gt (encode c)
    have hv : (f n).get hn ∈ f n := Part.get_mem hn
    have hv' := sound n _ hv
    have hv2 : (f n).get hn ∈ cf.eval n := by
      rw [hcf]
      exact hv
    obtain ⟨s, hs⟩ := evaln_complete.1 hv2
    obtain ⟨k₀, hk₀⟩ := haltCountBy_converges n
    refine ⟨Nat.pair n (Nat.pair s k₀), ?_⟩
    simp only [Nat.unpair_pair]
    refine ⟨hlt, ?_, ?_⟩
    · rw [hk₀ k₀ le_rfl, ← hv']
      exact hs
    · by_contra hg
      exact hc (guess_sound (by simpa using hg))

/-- **The true count is not computable.** The estimates converge to it; no program outputs
it. -/
theorem haltCount_not_computable : ¬ Computable haltCount := by
  intro h
  have hfin := exact_count_known_finitely_often (haltCount : ℕ →. ℕ) h.partrec
    (fun n v hv => by simpa using hv)
  exact Set.infinite_univ (hfin.subset fun n _ => by simp)

/-- **No computable waiting time is always enough.** Pick any computable rule `m` for how long
to run before reading off the estimate for the first `n` programs. For some `n` the estimate is
still short of the truth. -/
theorem estimate_always_lags (m : ℕ → ℕ) (hm : Computable m) :
    ∃ n, haltCountBy (m n) n < haltCount n := by
  by_contra hcon
  push Not at hcon
  exact haltCount_not_computable ((haltCountBy_computable.comp hm Computable.id).of_eq fun n =>
    le_antisymm (haltCountBy_le_haltCount _ _) (hcon n))

/-- **A safe ceiling almost never touches the truth.** Let `U k n` be any computable upper
estimate of the halting count that is never too low. Then `U` hits the true count, at any
stage `k`, for only finitely many `n`. -/
theorem ceiling_touches_finitely_often (U : ℕ → ℕ → ℕ) (hU : Computable₂ U)
    (safe : ∀ k n, haltCount n ≤ U k n) : {n | ∃ k, U k n = haltCount n}.Finite := by
  -- search for a moment when the floor meets the ceiling; report the floor
  have hb : Computable fun p : ℕ × ℕ =>
      decide (haltCountBy p.2.unpair.1 p.1 = U p.2.unpair.2 p.1) :=
    Primrec.eq.decide.to_comp.comp
      (haltCountBy_computable.comp
        (Computable.fst.comp (Computable.unpair.comp Computable.snd)) Computable.fst)
      (hU.comp (Computable.snd.comp (Computable.unpair.comp Computable.snd)) Computable.fst)
  have hfl : Computable₂ fun (n t : ℕ) => haltCountBy t.unpair.1 n :=
    haltCountBy_computable.comp
      (Computable.fst.comp (Computable.unpair.comp Computable.snd)) Computable.fst
  have hr : Partrec fun n : ℕ =>
      Nat.rfind (fun t => Part.some (decide (haltCountBy t.unpair.1 n = U t.unpair.2 n)) :
        ℕ →. Bool) :=
    Partrec.rfind hb.partrec
  have hf : Partrec fun n : ℕ =>
      (Nat.rfind (fun t => Part.some (decide (haltCountBy t.unpair.1 n = U t.unpair.2 n)) :
        ℕ →. Bool)).map fun t => haltCountBy t.unpair.1 n :=
    hr.map hfl
  refine (exact_count_known_finitely_often _ hf fun n v hv => ?_).subset fun n hn => ?_
  · obtain ⟨t, ht, rfl⟩ := (Part.mem_map_iff _).1 hv
    have ht' : true = decide (haltCountBy t.unpair.1 n = U t.unpair.2 n) :=
      Part.mem_some_iff.1 (Nat.rfind_spec ht)
    have heq : haltCountBy t.unpair.1 n = U t.unpair.2 n := of_decide_eq_true ht'.symm
    exact le_antisymm (haltCountBy_le_haltCount _ _) (heq ▸ safe _ _)
  · obtain ⟨k, hk⟩ := hn
    obtain ⟨k₀, hk₀⟩ := haltCountBy_converges n
    show (Nat.rfind (fun t => Part.some (decide (haltCountBy t.unpair.1 n = U t.unpair.2 n)) :
      ℕ →. Bool)).Dom
    exact Nat.rfind_dom.2 ⟨Nat.pair k₀ k, Part.mem_some_iff.2 (by
      simp only [Nat.unpair_pair]
      exact (decide_eq_true (by rw [hk₀ k₀ le_rfl, hk])).symm), fun _ => trivial⟩

/-- **The error bar never closes.** Run the computable lower estimate and any safe computable
upper estimate side by side. For all but finitely many `n`, the floor is strictly below the
ceiling at every pair of stages, forever. You have an estimate. You never learn how good it
is. -/
theorem error_bar_never_closes (U : ℕ → ℕ → ℕ) (hU : Computable₂ U)
    (safe : ∀ k n, haltCount n ≤ U k n) :
    ∃ N, ∀ n ≥ N, ∀ k k', haltCountBy k n < U k' n := by
  obtain ⟨N, hN⟩ := (ceiling_touches_finitely_often U hU safe).bddAbove
  refine ⟨N + 1, fun n hn k k' => ?_⟩
  have hne : U k' n ≠ haltCount n := fun h => by
    have hle : n ≤ N := hN ⟨k', h⟩
    omega
  exact lt_of_le_of_lt (haltCountBy_le_haltCount k n) (lt_of_le_of_ne (safe k' n) hne.symm)

/-! ## Chaitin's incompleteness theorem -/

theorem exists_program_for (x : ℕ) : ∃ n, (ofNat Code n).eval 0 = Part.some x :=
  ⟨encode (Code.const x), by rw [ofNat_encode]; exact eval_const x 0⟩

open Classical in
/-- **Program-size complexity**: the index of the first program, in the enumeration of all
programs, that outputs `x`. (Kolmogorov and Chaitin measure the program's length in bits; the
index plays the same role.) -/
noncomputable def complexity (x : ℕ) : ℕ := Nat.find (exists_program_for x)

open Classical in
theorem complexity_spec (x : ℕ) : (ofNat Code (complexity x)).eval 0 = Part.some x :=
  Nat.find_spec (exists_program_for x)

open Classical in
/-- **Upper bounds on complexity are easy**: any program that outputs `x` is a certificate. -/
theorem complexity_le {c : Code} {x : ℕ} (h : x ∈ c.eval 0) : complexity x ≤ encode c :=
  Nat.find_min' (exists_program_for x) (by rw [ofNat_encode]; exact Part.eq_some_iff.2 h)

/-- Different numbers have different shortest programs. -/
theorem complexity_injective : Function.Injective complexity := fun x y h => by
  have hx := complexity_spec x
  rw [h, complexity_spec y] at hx
  exact (Part.some_inj.1 hx).symm

/-- **Only finitely many numbers are simple**: at most `L + 1` numbers have complexity at most
`L`. Almost every number is complex. -/
theorem finitely_many_simple (L : ℕ) : {x | complexity x ≤ L}.Finite :=
  (Set.finite_le_nat L).preimage complexity_injective.injOn

/-- Numbers of arbitrarily high complexity exist. -/
theorem exists_complex (L : ℕ) : ∃ x, L < complexity x := by
  by_contra h
  push Not at h
  exact Set.infinite_univ ((finitely_many_simple L).subset fun x _ => h x)

/-- **Chaitin's incompleteness theorem.** Let `P (x, L)` mean "the system certifies that the
complexity of `x` exceeds `L`". Suppose a machine can list the certified pairs, and the system
is sound. Then there is a threshold `L₀` at or above which the system certifies **nothing**,
although all but finitely many numbers do have complexity above `L₀`.

Proof (Berry's paradox, made rigorous by the recursion theorem): let a program look up its own
index `e`, search for any certified pair `(x, L)` with `L ≥ e`, and output `x`. If the search
succeeded, a program of index `e` would output a number certified to need an index above `e`. -/
theorem chaitin_incompleteness (P : ℕ × ℕ → Prop) (hP : REPred P)
    (sound : ∀ x L, P (x, L) → L < complexity x) :
    ∃ L₀, ∀ x L, L₀ ≤ L → ¬ P (x, L) := by
  obtain ⟨cp, hcp⟩ := re_exists_steps hP
  -- the test, on a candidate t = (x, L, s): "L is at least my own index, and the lister
  -- confirms (x, L) within s steps"
  have hb : Computable fun p : (Code × ℕ) × ℕ =>
      decide (encode p.1.1 ≤ p.2.unpair.2.unpair.1) &&
        (evaln p.2.unpair.2.unpair.2 cp
          (encode (p.2.unpair.1, p.2.unpair.2.unpair.1))).isSome := by
    have hx : Computable fun p : (Code × ℕ) × ℕ => p.2.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp Computable.snd)
    have hL : Computable fun p : (Code × ℕ) × ℕ => p.2.unpair.2.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp
        (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
    have hs : Computable fun p : (Code × ℕ) × ℕ => p.2.unpair.2.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp
        (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
    have hev : Computable fun p : (Code × ℕ) × ℕ =>
        evaln p.2.unpair.2.unpair.2 cp (encode (p.2.unpair.1, p.2.unpair.2.unpair.1)) := by
      have h := primrec_evaln.to_comp.comp
        ((hs.pair (Computable.const cp)).pair (Computable.encode.comp (hx.pair hL)))
      exact h
    exact Primrec.and.to_comp.comp
      (Primrec.nat_le.decide.to_comp.comp
        (Computable.encode.comp (Computable.fst.comp Computable.fst)) hL)
      (Primrec.option_isSome.to_comp.comp hev)
  have hout : Computable₂ fun (_ : Code × ℕ) (t : ℕ) => t.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hr : Partrec fun p : Code × ℕ =>
      Nat.rfind (fun t => Part.some (decide (encode p.1 ≤ t.unpair.2.unpair.1) &&
        (evaln t.unpair.2.unpair.2 cp (encode (t.unpair.1, t.unpair.2.unpair.1))).isSome) :
          ℕ →. Bool) :=
    Partrec.rfind hb.partrec
  have hF : Partrec₂ fun (d : Code) (_ : ℕ) =>
      (Nat.rfind (fun t => Part.some (decide (encode d ≤ t.unpair.2.unpair.1) &&
        (evaln t.unpair.2.unpair.2 cp (encode (t.unpair.1, t.unpair.2.unpair.1))).isSome) :
          ℕ →. Bool)).map fun t => t.unpair.1 :=
    hr.map hout
  obtain ⟨c, hc⟩ := fixed_point₂ hF
  refine ⟨encode c, fun x L hL hPx => ?_⟩
  obtain ⟨s, hs⟩ := (hcp (x, L)).1 hPx
  have hdom : (Nat.rfind (fun t => Part.some (decide (encode c ≤ t.unpair.2.unpair.1) &&
      (evaln t.unpair.2.unpair.2 cp (encode (t.unpair.1, t.unpair.2.unpair.1))).isSome) :
        ℕ →. Bool)).Dom :=
    Nat.rfind_dom.2 ⟨Nat.pair x (Nat.pair L s), Part.mem_some_iff.2 (by
      simp only [Nat.unpair_pair]
      rw [hs, decide_eq_true hL]
      rfl), fun _ => trivial⟩
  obtain ⟨t, ht⟩ := Part.dom_iff_mem.1 hdom
  have ht' : (decide (encode c ≤ t.unpair.2.unpair.1) &&
      (evaln t.unpair.2.unpair.2 cp (encode (t.unpair.1, t.unpair.2.unpair.1))).isSome) = true :=
    (Part.mem_some_iff.1 (Nat.rfind_spec ht)).symm
  rw [Bool.and_eq_true, decide_eq_true_eq] at ht'
  have hP' : P (t.unpair.1, t.unpair.2.unpair.1) := (hcp _).2 ⟨_, ht'.2⟩
  have hmem : t.unpair.1 ∈ c.eval 0 := by
    rw [hc]
    exact Part.mem_map (fun t : ℕ => t.unpair.1) ht
  have h1 := complexity_le hmem
  have h2 := sound _ _ hP'
  omega

/-- **Complexity is not computable.** If it were, "the complexity of `x` exceeds `L`" would be
a sound, mechanical certificate at every level `L`, against Chaitin's theorem. -/
theorem complexity_not_computable : ¬ Computable complexity := by
  intro hK
  have hP : ComputablePred fun p : ℕ × ℕ => p.2 < complexity p.1 :=
    ComputablePred.computable_iff.2 ⟨fun p => decide (p.2 < complexity p.1),
      Primrec.nat_lt.decide.to_comp.comp Computable.snd (hK.comp Computable.fst), by
        funext p
        simp⟩
  obtain ⟨L₀, hL₀⟩ := chaitin_incompleteness _ hP.to_re fun _ _ h => h
  obtain ⟨x, hx⟩ := exists_complex L₀
  exact hL₀ x L₀ le_rfl hx

end YesAndBut
