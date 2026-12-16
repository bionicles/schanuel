/-
# Force-stop by construction: languages in which everything halts

The most radical way to "externally stop the pathological programs" is to forbid them in
advance: admit only programs from a restricted language in which nothing can loop.

**YES.** Such languages exist and are syntactically checkable. Here: programs with no
unbounded search (`loopFree`). Every one of them halts on every input (`loopFree_total`), and
membership is decidable — primitive recursive, even (`loopFree_primrec`). Inside this fence the
halting problem is trivial: the answer is always "halts".

**BUT.** The fence always excludes something worth having. *Any* decidable — indeed any
effectively enumerable — language of always-halting programs is missing a total computable
function (`total_language_misses_a_function`). Nothing pathological about the missing function:
it is the diagonal "run the `n`-th program on `n` and add one", which halts on every input.

You cannot have all three of: (1) every admitted program halts, (2) admission is checkable,
(3) every always-halting computable function has an admitted program. That is the same
trilemma as sound / effective / complete.
-/
module

public import YesAndBut.Turing.ManyValued

@[expose] public section

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Denumerable

namespace YesAndBut

/-! ## A syntactically total language -/

/-- A program is **loop-free** if it never uses unbounded search (`rfind'`). Bounded recursion
(`prec`) is allowed. These are, in effect, the primitive recursive programs. -/
def loopFree : Code → Bool
  | .zero => true
  | .succ => true
  | .left => true
  | .right => true
  | .pair cf cg => loopFree cf && loopFree cg
  | .comp cf cg => loopFree cf && loopFree cg
  | .prec cf cg => loopFree cf && loopFree cg
  | .rfind' _ => false

/-- **YES:** every loop-free program halts on every input. -/
theorem loopFree_total : ∀ c : Code, loopFree c = true → ∀ n, (c.eval n).Dom
  | .zero, _, n => by simp [eval, pure, PFun.pure]
  | .succ, _, n => by simp [eval]
  | .left, _, n => by simp [eval]
  | .right, _, n => by simp [eval]
  | .pair cf cg, h, n => by
    simp only [loopFree, Bool.and_eq_true] at h
    have hf := loopFree_total cf h.1 n
    have hg := loopFree_total cg h.2 n
    simp [eval, Seq.seq, hf, hg]
  | .comp cf cg, h, n => by
    simp only [loopFree, Bool.and_eq_true] at h
    have hg := loopFree_total cg h.2 n
    have hf := loopFree_total cf h.1 ((cg.eval n).get hg)
    simp only [eval]
    exact ⟨hg, hf⟩
  | .prec cf cg, h, n => by
    simp only [loopFree, Bool.and_eq_true] at h
    have key : ∀ a k, ((prec cf cg).eval (Nat.pair a k)).Dom := by
      intro a k
      induction k with
      | zero => rw [eval_prec_zero]; exact loopFree_total cf h.1 a
      | succ k ih =>
        rw [eval_prec_succ]
        simp only [Part.bind_eq_bind, Part.bind_dom]
        exact ⟨ih, loopFree_total cg h.2 _⟩
    have := key n.unpair.1 n.unpair.2
    rwa [Nat.pair_unpair] at this
  | .rfind' _, h, _ => by simp [loopFree] at h

/-- **YES:** being loop-free is decidable by a (primitive recursive) syntax check. -/
theorem loopFree_primrec : Primrec loopFree := by
  have h := primrec_recOn (α := Code) (σ := Bool) (c := id) Primrec.id
    (z := fun _ => true) (Primrec.const true)
    (s := fun _ => true) (Primrec.const true)
    (l := fun _ => true) (Primrec.const true)
    (r := fun _ => true) (Primrec.const true)
    (pr := fun _ _ _ hf hg => hf && hg)
    (Primrec.and.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (co := fun _ _ _ hf hg => hf && hg)
    (Primrec.and.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (pc := fun _ _ _ hf hg => hf && hg)
    (Primrec.and.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (rf := fun _ _ _ => false) (Primrec.const false)
  refine h.of_eq fun c => ?_
  induction c with
  | zero => rfl
  | succ => rfl
  | left => rfl
  | right => rfl
  | pair cf cg hf hg => simp only [loopFree, id] at hf hg ⊢; rw [← hf, ← hg]
  | comp cf cg hf hg => simp only [loopFree, id] at hf hg ⊢; rw [← hf, ← hg]
  | prec cf cg hf hg => simp only [loopFree, id] at hf hg ⊢; rw [← hf, ← hg]
  | rfind' cf _ => rfl

/-- Inside the fence, the halting problem is trivially decidable: the timeout decider's third
verdict is never needed, because "halts" is always the right answer. -/
theorem loopFree_halts {c : Code} (h : loopFree c = true) : Halts c :=
  loopFree_total c h 0

/-! ## BUT: every total language is missing a total computable function -/

/-- **No effective language of always-halting programs is complete.** Let `e 0, e 1, e 2, …` be
any computable listing of programs, each of which halts on every input. Then some total
computable function is computed by none of them.

The missing function is `n ↦ (result of program e n on input n) + 1`: perfectly well-behaved,
always halts, and differs from the `n`-th listed program at input `n`. -/
theorem total_language_misses_a_function (e : ℕ → Code) (he : Computable e)
    (htot : ∀ i n, ((e i).eval n).Dom) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ i, (e i).eval ≠ (f : ℕ →. ℕ) := by
  refine ⟨fun n => ((e n).eval n).get (htot n n) + 1, ?_, fun i hi => ?_⟩
  · have hp : Partrec fun n : ℕ => ((e n).eval n).map (· + 1) :=
      (eval_part.comp he Computable.id).map (Computable.succ.comp Computable.snd).to₂
    exact hp.of_eq_tot fun n => (Part.mem_map_iff _).2 ⟨_, Part.get_mem _, rfl⟩
  · have hv : ((e i).eval i).get (htot i i) ∈ (e i).eval i := Part.get_mem _
    have h1 : (e i).eval i = Part.some (((e i).eval i).get (htot i i) + 1) := congrFun hi i
    generalize ((e i).eval i).get (htot i i) = v at hv h1
    rw [h1] at hv
    have := Part.mem_some_iff.1 hv
    omega

/-- The same for a *decidable* fence: if `A` is a computable admission test and every admitted
program always halts, then some total computable function has no admitted program. -/
theorem decidable_total_language_misses_a_function (A : Code → Bool) (hA : Computable A)
    (htot : ∀ c, A c = true → ∀ n, (c.eval n).Dom) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ c, A c = true → c.eval ≠ (f : ℕ →. ℕ) := by
  let e : ℕ → Code := fun n => bif A (ofNat Code n) then ofNat Code n else Code.zero
  have he : Computable e :=
    Computable.cond (hA.comp (Computable.ofNat Code)) (Computable.ofNat Code)
      (Computable.const Code.zero)
  have hetot : ∀ i n, ((e i).eval n).Dom := by
    intro i n
    by_cases h : A (ofNat Code i) = true
    · simpa [e, h] using htot _ h n
    · simp [e, h, eval, pure, PFun.pure]
  obtain ⟨f, hf, hne⟩ := total_language_misses_a_function e he hetot
  refine ⟨f, hf, fun c hc hcf => hne (encode c) ?_⟩
  simpa [e, hc] using hcf

/-- **BUT, concretely:** some total computable function is not computed by any loop-free
program. (The Ackermann function is the famous example; the diagonal gives one for free.)
Banning unbounded loops makes halting decidable *and* costs you real, well-behaved functions. -/
theorem loopFree_misses_a_function :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ c, loopFree c = true → c.eval ≠ (f : ℕ →. ℕ) :=
  decidable_total_language_misses_a_function loopFree loopFree_primrec.to_comp loopFree_total

/-! ## The watchdog: force-stop from outside -/

/-- **Running under a watchdog.** An external supervisor grants program `c` on input `n` a
budget of `t c n` steps and kills it when the budget runs out. The result is `some v` if the
program finished with output `v`, and `none` if it was killed. -/
def supervised (t : Code → ℕ → ℕ) (c : Code) (n : ℕ) : Option ℕ := evaln (t c n) c n

/-- **YES:** under a watchdog with a computable timeout policy, every run ends, and the whole
supervised system is one computable total function. There is no halting problem left. -/
theorem supervised_computable {t : Code → ℕ → ℕ} (ht : Computable₂ t) :
    Computable₂ (supervised t) :=
  primrec_evaln.to_comp.comp ((ht.pair Computable.fst).pair Computable.snd)

/-- A supervised run never invents an answer: if it reports `v`, the program really outputs `v`. -/
theorem supervised_sound {t : Code → ℕ → ℕ} {c : Code} {n v : ℕ} (h : supervised t c n = some v) :
    v ∈ c.eval n :=
  evaln_sound h

/-- **BUT: every watchdog kills a total function in all of its implementations.** Fix *any*
computable timeout policy `t` — as generous as you like, depending on the program and the input
however you like. Then there is a total computable function `g` (it halts on every input,
nothing pathological about it) such that **no program at all** computes `g` under the watchdog:
whichever program `c` you write for it, there is an input on which the supervised run of `c`
is killed or gives a different answer.

Externally stopping programs does remove the halting problem — by removing computations that
were going to finish. -/
theorem watchdog_kills_a_total_function (t : Code → ℕ → ℕ) (ht : Computable₂ t) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ c : Code, ∃ n, supervised t c n ≠ some (g n) := by
  refine ⟨fun n => ((supervised t (ofNat Code n) n).map Nat.succ).getD 0, ?_, fun c => ?_⟩
  · have h1 : Computable fun n : ℕ => supervised t (ofNat Code n) n :=
      (supervised_computable ht).comp (Computable.ofNat Code) Computable.id
    exact Computable.option_getD
      (Computable.option_map h1 (Computable.succ.comp Computable.snd).to₂) (Computable.const 0)
  · refine ⟨encode c, ?_⟩
    simp only [ofNat_encode]
    cases h : supervised t c (encode c) <;> simp

/-- In particular: *every correct program* for that function gets killed on some input. The
function is innocent, each of its implementations is innocent, and the watchdog stops them all. -/
theorem watchdog_kills_every_implementation (t : Code → ℕ → ℕ) (ht : Computable₂ t) :
    ∃ g : ℕ → ℕ, Computable g ∧
      ∀ c : Code, c.eval = (g : ℕ →. ℕ) → ∃ n, supervised t c n = none := by
  obtain ⟨g, hg, hkill⟩ := watchdog_kills_a_total_function t ht
  refine ⟨g, hg, fun c hc => ?_⟩
  obtain ⟨n, hn⟩ := hkill c
  refine ⟨n, ?_⟩
  cases h : supervised t c n with
  | none => rfl
  | some v =>
    have hv : v ∈ c.eval n := supervised_sound h
    rw [hc] at hv
    have : v = g n := Part.mem_some_iff.1 hv
    exact absurd (this ▸ h) hn

end YesAndBut
