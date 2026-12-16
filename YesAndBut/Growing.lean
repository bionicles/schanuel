/-
# Growing systems: does the inverter show a way to outrun Gödel?

The inverter of the `k`-step decider halts just after step `k`. So give the decider a bigger
budget and it handles that inverter. There is a new inverter for the bigger budget, of course;
raise the budget again. Is a system that *keeps growing* immune?

**YES.** Growth beats every fixed obstacle. The inverter that defeats stage `k` is decided
correctly at a later stage (`stage_obstacle_caught_later`). More strongly: no program is
undecided by *every* sound decider (`no_absolutely_undecided_program`). Gödel and Turing never
produce one question that is unanswerable in principle.

**AND.** In the limit, the growing timeout decider is right about every program
(`guess_converges`), and no stage is the last (`no_best_decider`).

**BUT.** If the growth itself follows a rule a machine could carry out, then the whole growing
process is *one* system, and the theorems apply to it as a whole:

* a mechanically growing family of sound deciders, all stages taken together, leaves some
  looping program uncertified **at every stage** (`growing_deciders_miss_a_looper`);
* a mechanically growing chain of consistent theories has a sentence that is undecided
  **at every stage** (`FormalSystem.growing_system_still_incomplete`).

The theorems say "for every system there is a hard question", not "there is a question hard for
every system". Growth exploits the gap between those two sentences — and a mechanical growth
rule closes it again. To stay ahead forever the growth must itself be non-mechanical, which is
hole 2 (`Holes.truth_not_effective`).

(Turing studied exactly this in 1939, *Systems of logic based on ordinals*; Feferman continued
it in 1962. Their finding, cited here and not formalised: iterating "add the consistency
statement" along the ordinals can capture every true statement of the form "this program never
halts" — but only if you are handed the right path through the ordinals, and choosing the path
is itself not computable.)
-/
module

public import YesAndBut.Turing.ManyValued
public import YesAndBut.Godel.Incompleteness

@[expose] public section

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Denumerable

namespace YesAndBut

/-! ## YES: growth beats every fixed obstacle -/

/-- **Each stage's obstacle is overcome by a later stage.** For every budget `k` there is a
program that halts, that the `k`-step decider must give up on — and that a larger budget
decides correctly. (The inverter of stage `k` is such a program.) -/
theorem stage_obstacle_caught_later (k : ℕ) :
    ∃ c, Halts c ∧ fuel k c = Verdict.stop ∧ ∃ k', k < k' ∧ fuel k' c = Verdict.halts := by
  obtain ⟨c, hc, hh⟩ := must_stop_a_halter (fuel k)
    (fuel_computable.comp (Computable.const k) Computable.id) (fuel_sound k)
  obtain ⟨K, hK⟩ := fuel_complete_in_limit hh
  exact ⟨c, hh, hc, max K (k + 1), by omega, hK _ (le_max_left _ _)⟩

/-- **No program is absolutely undecidable.** For every single program there is a sound
computable decider that commits on it. Undecidability is never a property of one program; it is
a property of one decider facing all programs. -/
theorem no_absolutely_undecided_program (c : Code) :
    ∃ H : Code → Verdict, Computable H ∧ Sound H ∧ H c ≠ Verdict.stop := by
  classical
  have hdec : Computable fun c' : Code => decide (c' = c) :=
    (Primrec.eq.comp Primrec.id (Primrec.const c)).decide.to_comp
  by_cases h : Halts c
  · refine ⟨fun c' => bif decide (c' = c) then Verdict.halts else Verdict.stop,
      Computable.cond hdec (Computable.const _) (Computable.const _), fun c' => ?_, by simp⟩
    by_cases hc : c' = c
    · subst hc; simp [h]
    · simp [hc]
  · refine ⟨fun c' => bif decide (c' = c) then Verdict.loops else Verdict.stop,
      Computable.cond hdec (Computable.const _) (Computable.const _), fun c' => ?_, by simp⟩
    by_cases hc : c' = c
    · subst hc; simp [h]
    · simp [hc]

/-! ## BUT: a mechanically growing system is still one system -/

/-- **A growing decider never finishes the job.** Let `H 0, H 1, H 2, …` be any sequence of sound
three-valued deciders produced by a single computable rule. Then some program loops forever and
is certified as looping by **none** of them — not at stage 0, not at stage a billion.

Reason: if every looping program were eventually certified, then "wait for some stage to say
*loops*" would semi-decide looping, which is impossible. -/
theorem growing_deciders_miss_a_looper (H : ℕ → Code → Verdict) (hH : Computable₂ H)
    (hs : ∀ k, Sound (H k)) : ∃ c, ¬ Halts c ∧ ∀ k, H k c ≠ Verdict.loops := by
  by_contra hcon
  have hall : ∀ c, ¬ Halts c → ∃ k, H k c = Verdict.loops := by
    intro c hc
    by_contra hk
    push Not at hk
    exact hcon ⟨c, hc, hk⟩
  -- search through the stages for one that says "loops"
  have hcomp : Computable fun p : Code × ℕ => H p.2 p.1 == some false :=
    (Primrec.dom_finite fun v : Option Bool => v == some false).to_comp.comp
      (hH.comp Computable.snd Computable.fst)
  have hp : Partrec fun c : Code =>
      Nat.rfind (fun k => Part.some (H k c == some false) : ℕ →. Bool) :=
    Partrec.rfind hcomp.partrec
  refine looping_not_semidecidable (hp.dom_re.of_eq fun c => ⟨fun h => ?_, fun hc => ?_⟩)
  · obtain ⟨k, hk, -⟩ := Nat.rfind_dom.1 h
    have hk' : (H k c == some false) = true := (Part.mem_some_iff.1 hk).symm
    exact (hs k c).2 (by simpa using hk')
  · obtain ⟨k, hk⟩ := hall c hc
    exact Nat.rfind_dom.2 ⟨k, Part.mem_some_iff.2 (by simp [hk]), fun _ => trivial⟩

/-- **A listable predicate has finite witnesses.** If a machine can list the things satisfying
`P`, then there is one program `c` such that `P a` holds exactly when `c` halts on `a` within
some finite number of steps. -/
theorem re_exists_steps {α : Type} [Primcodable α] {P : α → Prop} (hP : REPred P) :
    ∃ c : Code, ∀ a, P a ↔ ∃ k, (evaln k c (encode a)).isSome := by
  obtain ⟨c, hc⟩ := exists_code.1 hP
  refine ⟨c, fun x => ?_⟩
  have h1 : (c.eval (encode x)).Dom ↔ P x := by
    rw [hc]
    simp [encodek, Part.dom_iff_mem]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 (h1.2 hx)
    obtain ⟨k, hk⟩ := evaln_complete.1 hy
    exact ⟨k, Option.isSome_iff_exists.2 ⟨y, hk⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hk
    exact h1.1 (Part.dom_iff_mem.2 ⟨y, evaln_sound hy⟩)

/-- **Listable predicates are closed under "there exists a stage".** If a machine can list the
pairs `(n, a)` with `P (n, a)`, a machine can list the `a` for which some `n` works: interleave
the searches. -/
theorem re_exists_nat {α : Type} [Primcodable α] {P : ℕ × α → Prop} (hP : REPred P) :
    REPred fun a => ∃ n, P (n, a) := by
  obtain ⟨c, hdom⟩ := re_exists_steps hP
  -- one search over pairs (stage, step budget)
  have hq : Computable fun p : α × ℕ =>
      (evaln p.2.unpair.2 c (encode (p.2.unpair.1, p.1))).isSome :=
    (Primrec.option_isSome.comp (primrec_evaln.comp (Primrec.pair
      (Primrec.pair (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.const c))
      (Primrec.encode.comp (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
        Primrec.fst))))).to_comp
  have hp : Partrec fun a : α => Nat.rfind
      (fun m => Part.some (evaln m.unpair.2 c (encode (m.unpair.1, a))).isSome : ℕ →. Bool) :=
    Partrec.rfind hq.partrec
  refine hp.dom_re.of_eq fun a => ⟨fun h => ?_, ?_⟩
  · obtain ⟨m, hm, -⟩ := Nat.rfind_dom.1 h
    exact ⟨m.unpair.1, (hdom _).2 ⟨m.unpair.2, (Part.mem_some_iff.1 hm).symm⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨k, hk⟩ := (hdom _).1 hn
    exact Nat.rfind_dom.2
      ⟨Nat.pair n k, Part.mem_some_iff.2 (by simp only [Nat.unpair_pair]; exact hk.symm),
        fun _ => trivial⟩

namespace FormalSystem

variable {S : Type} [Primcodable S]

/-- **A growing theory is still incomplete.** Let `T 0 ⊆ T 1 ⊆ T 2 ⊆ …` be theories, each
consistent, where the growth is mechanical: one machine lists the pairs
*(stage, theorem of that stage)*. Suppose stage 0 is already expressive. Then there is a single
sentence that is neither provable nor refutable **at any stage**.

So "keep adding the Gödel sentence as a new axiom, forever" does not outrun Gödel: the whole
infinite process, being describable by a rule, has a Gödel sentence of its own. -/
theorem growing_system_still_incomplete (T : ℕ → FormalSystem S) (neg : S → S)
    (hneg : ∀ n, (T n).neg = neg) (hnegc : Computable neg)
    (hre : REPred fun p : ℕ × S => (T p.1).Provable p.2)
    (hmono : ∀ n s, (T n).Provable s → (T (n + 1)).Provable s)
    (hcons : ∀ n, (T n).Consistent)
    (φ : Code → S) (hφ : Computable φ)
    (h0 : ∀ c : Code, c.eval 0 = Part.some 0 → (T 0).Provable (φ c))
    (h1 : ∀ c : Code, c.eval 0 = Part.some 1 → (T 0).Provable (neg (φ c))) :
    ∃ c, ∀ n, (T n).Independent (φ c) := by
  -- the union of all stages, as one formal system
  let U : FormalSystem S := ⟨fun s => ∃ n, (T n).Provable s, neg⟩
  have hle : ∀ m n, m ≤ n → ∀ s, (T m).Provable s → (T n).Provable s := by
    intro m n hmn
    induction hmn with
    | refl => exact fun _ h => h
    | step _ ih => exact fun s h => hmono _ s (ih s h)
  have hUE : U.Effective := ⟨re_exists_nat hre, hnegc⟩
  have hUC : U.Consistent := by
    rintro s ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine hcons (max m n) s ⟨hle m _ (le_max_left _ _) s hm, ?_⟩
    rw [hneg]
    exact hle n _ (le_max_right _ _) _ hn
  obtain ⟨c, hc1, hc2⟩ := U.godel_rosser hUE hUC φ hφ
    (fun c hc => ⟨0, h0 c hc⟩) (fun c hc => ⟨0, h1 c hc⟩)
  refine ⟨c, fun n => ⟨fun h => hc1 ⟨n, h⟩, fun h => hc2 ⟨n, ?_⟩⟩⟩
  rw [hneg] at h
  exact h

end FormalSystem

end YesAndBut
