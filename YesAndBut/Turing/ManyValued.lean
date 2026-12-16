/-
# Turing with more than two outputs: halt / loop / STOP

The hunch under test:

> Turing is right about strict yes/no. But give the decider a third output — "stop": refuse to
> answer and forcibly kill the program — and use it on the pathological programs that invert
> the decider. Then decide everything else.

**YES.** A decider with a third verdict is *not* refuted by the diagonal argument. Sound
three-valued deciders exist (`fuel_sound`), they can be made correct on any finite set you like,
and there is an infinite ladder of better and better ones (`no_best_decider`,
`fuel_complete_in_limit`). In the limit the truth is even reached for every single program
(`guess_converges`).

**BUT.** The third verdict cannot be reserved for "pathological" programs:

* every sound decider must say STOP on some program that halts **and** on some program that
  loops (`must_stop_a_halter`, `must_stop_a_looper`);
* the set of programs that fool a given yes/no decider is undecidable
  (`wrong_set_undecidable`, previous file), so any decidable STOP-set that covers them must
  also kill innocent programs (`must_stop_innocent`);
* a fourth output, or a fortieth, changes nothing (`many_valued_must_stop`, `four_valued`);
* nobody can compute how long to wait before giving up (`no_computable_runtime_bound`).

The slogan: *the number of outputs was never the problem. Being required to commit on every
input was.* A third output buys consistency at the price of completeness — Gödel's trade.
-/
module

public import YesAndBut.Turing.Classic
public import Mathlib.Data.Fintype.Option

@[expose] public section

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Denumerable

namespace YesAndBut

/-! ## Verdicts -/

/-- A three-valued verdict. `some true` = "halts", `some false` = "loops", `none` = "STOP: no
verdict; kill it". -/
abbrev Verdict := Option Bool

namespace Verdict
/-- The verdict "this program halts". -/
abbrev halts : Verdict := some true
/-- The verdict "this program runs forever". -/
abbrev loops : Verdict := some false
/-- The third output: no verdict; the supervisor force-stops the program. -/
abbrev stop : Verdict := none
end Verdict

/-- A three-valued decider is **sound** if it never lies: whenever it commits to "halts" or
"loops", it is right. It may say `stop` whenever it likes. -/
def Sound (H : Code → Verdict) : Prop :=
  ∀ c, (H c = Verdict.halts → Halts c) ∧ (H c = Verdict.loops → ¬ Halts c)

/-! ## YES, AND: sound three-valued deciders exist -/

/-- The `k`-step guess: run `c` with a budget of `k`; report whether it finished in time. -/
def guess (k : ℕ) (c : Code) : Bool := (evaln k c 0).isSome

theorem guess_computable : Computable₂ guess :=
  (Primrec.option_isSome.comp
    (primrec_evaln.comp (Primrec.pair Primrec.id (Primrec.const 0)))).to_comp

theorem guess_sound {k : ℕ} {c : Code} (h : guess k c = true) : Halts c := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  exact Part.dom_iff_mem.2 ⟨x, evaln_sound hx⟩

theorem guess_mono {k k' : ℕ} (hk : k ≤ k') {c : Code} (h : guess k c = true) :
    guess k' c = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  exact Option.isSome_iff_exists.2 ⟨x, evaln_mono hk hx⟩

theorem exists_guess_of_halts {c : Code} (h : Halts c) : ∃ k, guess k c = true := by
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 h
  obtain ⟨k, hk⟩ := evaln_complete.1 hx
  exact ⟨k, Option.isSome_iff_exists.2 ⟨x, hk⟩⟩

/-- **Timeout decider.** Run for `k` steps. If it finished: "halts". Otherwise: STOP. -/
def fuel (k : ℕ) (c : Code) : Verdict := bif guess k c then Verdict.halts else Verdict.stop

/-- The timeout decider is computable (uniformly in the budget). -/
theorem fuel_computable : Computable₂ fuel :=
  Computable.cond guess_computable (Computable.const _) (Computable.const _)

/-- **YES:** the timeout decider never lies. A halt/loop/STOP decider exists. -/
theorem fuel_sound (k : ℕ) : Sound (fuel k) := by
  intro c
  unfold fuel
  cases h : guess k c
  · simp
  · simpa using guess_sound h

/-- **AND:** more budget only ever helps... -/
theorem fuel_mono {k k' : ℕ} (hk : k ≤ k') {c : Code} (h : fuel k c = Verdict.halts) :
    fuel k' c = Verdict.halts := by
  unfold fuel at h ⊢
  cases hg : guess k c
  · simp [hg] at h
  · simp [guess_mono hk hg]

/-- **AND:** ...and every halting program is eventually recognised, for good. -/
theorem fuel_complete_in_limit {c : Code} (h : Halts c) :
    ∃ k, ∀ k' ≥ k, fuel k' c = Verdict.halts := by
  obtain ⟨k, hk⟩ := exists_guess_of_halts h
  exact ⟨k, fun k' hk' => by simp [fuel, guess_mono hk' hk]⟩

/-- **AND (halting is decidable in the limit).** For *every* program — pathological or not —
the sequence of guesses `guess 0 c, guess 1 c, guess 2 c, …` is eventually constant and
eventually **correct**. A decider that is allowed to change its mind (once!) gets everything
right. (Gold 1965, Putnam 1965: "trial and error predicates".) -/
theorem guess_converges (c : Code) : ∃ k₀, ∀ k ≥ k₀, (guess k c = true ↔ Halts c) := by
  by_cases h : Halts c
  · obtain ⟨k, hk⟩ := exists_guess_of_halts h
    exact ⟨k, fun k' hk' => ⟨fun _ => h, fun _ => guess_mono hk' hk⟩⟩
  · exact ⟨0, fun k _ => ⟨guess_sound, fun h' => absurd h' h⟩⟩

/-- **BUT:** you can never know that the guesses have settled. No computable function bounds
the running time of halting programs: for every computable "patience" `m` there is a program
that does halt, but only after its allotted `m c` steps have run out. -/
theorem no_computable_runtime_bound (m : Code → ℕ) (hm : Computable m) :
    ∃ c, Halts c ∧ guess (m c) c = false := by
  by_contra hcon
  refine no_two_valued_decider (fun c => guess (m c) c) (guess_computable.comp hm Computable.id)
    fun c => ⟨guess_sound, fun h => ?_⟩
  by_contra hg
  exact hcon ⟨c, h, by simpa using hg⟩

/-! ## BUT: the STOP verdict cannot be confined to pathological programs -/

/-- **Every sound decider says STOP on a program that halts.** -/
theorem must_stop_a_halter (H : Code → Verdict) (hH : Computable H) (hs : Sound H) :
    ∃ c, H c = Verdict.stop ∧ Halts c := by
  by_contra hcon
  refine no_two_valued_decider (fun c => H c == some true)
    ((Primrec.dom_finite fun v : Option Bool => v == some true).to_comp.comp hH) fun c => ?_
  constructor
  · intro h
    exact (hs c).1 (by simpa using h)
  · intro h
    rcases hc : H c with _ | b
    · exact absurd ⟨c, hc, h⟩ hcon
    · cases b
      · exact absurd h ((hs c).2 hc)
      · simp [hc]

/-- **Every sound decider says STOP on a program that loops.** -/
theorem must_stop_a_looper (H : Code → Verdict) (hH : Computable H) (hs : Sound H) :
    ∃ c, H c = Verdict.stop ∧ ¬ Halts c := by
  by_contra hcon
  refine no_two_valued_decider (fun c => !(H c == some false))
    ((Primrec.dom_finite fun v : Option Bool => !(v == some false)).to_comp.comp hH) fun c => ?_
  constructor
  · intro h
    rcases hc : H c with _ | b
    · by_contra hh
      exact hcon ⟨c, hc, hh⟩
    · cases b
      · simp [hc] at h
      · exact (hs c).1 hc
  · intro h
    rcases hc : H c with _ | b
    · simp [hc]
    · cases b
      · exact absurd h ((hs c).2 hc)
      · simp [hc]

/-- So a sound decider can be complete neither for the halting programs nor for the looping
ones. -/
theorem not_complete_for_halters (H : Code → Verdict) (hH : Computable H) (hs : Sound H) :
    ¬ ∀ c, Halts c → H c = Verdict.halts := fun h => by
  obtain ⟨c, hc, hh⟩ := must_stop_a_halter H hH hs
  simp [h c hh] at hc

theorem not_complete_for_loopers (H : Code → Verdict) (hH : Computable H) (hs : Sound H) :
    ¬ ∀ c, ¬ Halts c → H c = Verdict.loops := fun h => by
  obtain ⟨c, hc, hh⟩ := must_stop_a_looper H hH hs
  simp [h c hh] at hc

/-- **There is no best decider.** Every sound computable decider can be strictly improved: some
other sound computable decider agrees with it wherever it committed, and commits on a program
where it said STOP. An endless ladder — with no top rung. -/
theorem no_best_decider (H : Code → Verdict) (hH : Computable H) (hs : Sound H) :
    ∃ H' : Code → Verdict, Computable H' ∧ Sound H' ∧
      (∀ c, H c ≠ Verdict.stop → H' c = H c) ∧ ∃ c, H c = Verdict.stop ∧ H' c ≠ Verdict.stop := by
  classical
  obtain ⟨c₀, hc₀, hh₀⟩ := must_stop_a_halter H hH hs
  refine ⟨fun c => bif decide (c = c₀) then Verdict.halts else H c, ?_, ?_, ?_, ?_⟩
  · exact Computable.cond
      (Primrec.eq.comp Primrec.id (Primrec.const c₀)).decide.to_comp (Computable.const _) hH
  · intro c
    by_cases hc : c = c₀
    · subst hc; simp [hh₀]
    · simpa [hc] using hs c
  · intro c hc
    have : c ≠ c₀ := fun h => hc (h ▸ hc₀)
    simp [this]
  · exact ⟨c₀, hc₀, by simp⟩

/-! ## Force-stopping the programs that invert `H` -/

/-- The supervisor built from a yes/no decider `H` and a kill-list `Q`: programs on the list are
force-stopped, the rest get `H`'s answer. -/
def forceStop (H Q : Code → Bool) (c : Code) : Verdict := bif Q c then Verdict.stop else some (H c)

theorem forceStop_computable {H Q : Code → Bool} (hH : Computable H) (hQ : Computable Q) :
    Computable (forceStop H Q) :=
  Computable.cond hQ (Computable.const _) (Computable.option_some.comp hH)

/-- **YES:** if the kill-list covers every program that `H` gets wrong, the supervised decider
never lies. The plan works *if* you can produce such a list. -/
theorem forceStop_sound (H Q : Code → Bool) (hcover : ∀ c, WrongOn H c → Q c = true) :
    Sound (forceStop H Q) := by
  intro c
  have hc := hcover c
  unfold WrongOn at hc
  unfold forceStop
  by_cases hh : Halts c <;> cases hQ : Q c <;> cases hHc : H c <;> simp_all

/-- **BUT:** any computable kill-list that covers all the programs `H` gets wrong also kills a
program `H` was *right* about. You cannot stop exactly the pathological ones. -/
theorem must_stop_innocent (H Q : Code → Bool) (hH : Computable H) (hQ : Computable Q)
    (hcover : ∀ c, WrongOn H c → Q c = true) : ∃ c, Q c = true ∧ ¬ WrongOn H c := by
  by_contra hcon
  refine wrong_set_undecidable H hH
    (ComputablePred.computable_iff.2 ⟨Q, hQ, funext fun c => propext ⟨hcover c, fun hq => ?_⟩⟩)
  by_contra hw
  exact hcon ⟨c, hq, hw⟩

/-- **BUT:** and the kill-list necessarily contains both a program that would have halted on
its own and a program that would have run forever. -/
theorem forceStop_kills_both (H Q : Code → Bool) (hH : Computable H) (hQ : Computable Q)
    (hcover : ∀ c, WrongOn H c → Q c = true) :
    (∃ c, Q c = true ∧ Halts c) ∧ (∃ c, Q c = true ∧ ¬ Halts c) := by
  have hs := forceStop_sound H Q hcover
  have hc := forceStop_computable hH hQ
  obtain ⟨c₁, h₁, hh₁⟩ := must_stop_a_halter _ hc hs
  obtain ⟨c₂, h₂, hh₂⟩ := must_stop_a_looper _ hc hs
  refine ⟨⟨c₁, ?_, hh₁⟩, ⟨c₂, ?_, hh₂⟩⟩
  · unfold forceStop at h₁; cases hq : Q c₁ <;> simp_all
  · unfold forceStop at h₂; cases hq : Q c₂ <;> simp_all

/-! ## Four outputs, or forty -/

/-- **Any number of outputs.** Let the decider answer in an arbitrary type `V` of verdicts, and
let `commit` say which verdicts count as a definite "halts" / "loops" (everything else —
"stop", "unknown", "pathological", "both", "ask again later", … — is non-committal).
If the definite verdicts are never wrong, then the non-committal ones are issued both to a
halting program and to a looping program. -/
theorem many_valued_must_stop {V : Type*} [Primcodable V] (H : Code → V) (hH : Computable H)
    (commit : V → Verdict) (hcommit : Computable commit) (hs : Sound fun c => commit (H c)) :
    (∃ c, commit (H c) = Verdict.stop ∧ Halts c) ∧
      (∃ c, commit (H c) = Verdict.stop ∧ ¬ Halts c) :=
  ⟨must_stop_a_halter _ (hcommit.comp hH) hs, must_stop_a_looper _ (hcommit.comp hH) hs⟩

/-- **Four outputs (Belnap).** A verdict is a pair *(told "halts"?, told "loops"?)*:
`(true,false)` = halts, `(false,true)` = loops, `(false,false)` = neither/unknown,
`(true,true)` = both/paradoxical. If the two definite verdicts are never wrong, then the two
extra verdicts between them cover both a halting and a looping program. -/
theorem four_valued (H : Code → Bool × Bool) (hH : Computable H)
    (h_yes : ∀ c, H c = (true, false) → Halts c) (h_no : ∀ c, H c = (false, true) → ¬ Halts c) :
    (∃ c, Halts c ∧ (H c = (false, false) ∨ H c = (true, true))) ∧
      (∃ c, ¬ Halts c ∧ (H c = (false, false) ∨ H c = (true, true))) := by
  let commit : Bool × Bool → Verdict := fun v =>
    bif v.1 && !v.2 then Verdict.halts else bif v.2 && !v.1 then Verdict.loops else Verdict.stop
  have hcommit : Computable commit := (Primrec.dom_finite commit).to_comp
  have hs : Sound fun c => commit (H c) := by
    intro c
    have hy := h_yes c
    have hn := h_no c
    rcases hc : H c with ⟨_ | _, _ | _⟩ <;> simp_all [commit]
  obtain ⟨⟨c₁, h₁, hh₁⟩, ⟨c₂, h₂, hh₂⟩⟩ := many_valued_must_stop H hH commit hcommit hs
  refine ⟨⟨c₁, hh₁, ?_⟩, ⟨c₂, hh₂, ?_⟩⟩
  · rcases hc : H c₁ with ⟨_ | _, _ | _⟩ <;> simp_all [commit]
  · rcases hc : H c₂ with ⟨_ | _, _ | _⟩ <;> simp_all [commit]

end YesAndBut
