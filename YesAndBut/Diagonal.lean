/-
# The diagonal engine

Cantor, Russell, Gödel, Tarski and Turing all run on one motor: **Lawvere's fixed-point theorem**.

> If a type `A` can "name" every function `A → B` (there is a surjection `A → (A → B)`),
> then every function `B → B` has a fixed point.

Read contrapositively: *if some `f : B → B` has no fixed point, then `A` cannot name all of its
own `B`-valued properties.*  With `B = Bool` and `f = not` this is Cantor / Turing; with
`B = Prop` and `f = Not` it is Russell / Gödel / Tarski.

So the classical impossibility results all rest on one innocent-looking fact:

    negation has no fixed point.

This file proves the engine, and then asks **where that fact is true and where it fails**:

| truth values                  | does `not` have a fixed point? | who lives there               |
|-------------------------------|--------------------------------|-------------------------------|
| `Bool`, `Prop`                | no                             | Turing's yes/no decider       |
| three values (yes/no/unknown) | yes: `unknown`                 | Kleene K3, "halt/loop/stop"   |
| four values (Belnap)          | yes: `neither` and `both`      | gaps and gluts                |
| `[0,1]`                       | yes: `1/2`                     | fuzzy / probabilistic         |
| `Part Bool` (may diverge)     | yes: the infinite loop         | actual programs               |

That table is the precise sense in which "more than two outputs" escapes the *contradiction*.
The other files show what the escape costs.
-/
module

public import Mathlib.Data.Part
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace YesAndBut

/-! ## 1. The engine -/

/-- **Lawvere's fixed-point theorem.** If `e` names every function `A → B` by an element of `A`,
then every `f : B → B` has a fixed point. The witness is the diagonal `e a a`, where `a` is a
name for `x ↦ f (e x x)`. -/
theorem lawvere {A B : Type*} (e : A → A → B) (he : Function.Surjective e) (f : B → B) :
    ∃ b, f b = b := by
  obtain ⟨a, ha⟩ := he (fun x => f (e x x))
  exact ⟨e a a, (congrFun ha a).symm⟩

/-- The diagonal argument, contrapositive form: a fixed-point-free `f : B → B` forbids any
naming of all functions `A → B` by elements of `A`. -/
theorem no_naming_of_fixed_point_free {A B : Type*} (f : B → B) (hf : ∀ b, f b ≠ b)
    (e : A → A → B) : ¬ Function.Surjective e := fun he =>
  let ⟨b, hb⟩ := lawvere e he f
  hf b hb

/-! ## 2. Two-valued worlds: negation has no fixed point -/

/-- Boolean negation never returns its input. -/
theorem bool_not_fixed_point_free : ∀ b : Bool, (!b) ≠ b := by decide

/-- No proposition is equivalent to its own negation. Note: this proof is *constructive*; it
uses the hypothesis `h` twice (contraction) but never excluded middle. Intuitionism does not
escape the liar. -/
theorem prop_not_fixed_point_free (p : Prop) : ¬ (¬p ↔ p) := fun h =>
  have hnp : ¬p := fun hp => h.mpr hp hp
  hnp (h.mp hnp)

/-- **Cantor**: no type surjects onto its own `Bool`-valued predicates. -/
theorem cantor_bool {A : Type*} (e : A → A → Bool) : ¬ Function.Surjective e :=
  no_naming_of_fixed_point_free (fun b => !b) bool_not_fixed_point_free e

/-- **Cantor / Russell**: no type surjects onto its own `Prop`-valued predicates (its subsets). -/
theorem cantor_prop {A : Type*} (e : A → A → Prop) : ¬ Function.Surjective e :=
  no_naming_of_fixed_point_free Not (fun p hp => prop_not_fixed_point_free p (Iff.of_eq hp)) e

/-- **Russell / Turing, model-free.** Take *any* collection `P` of "programs" and *any* relation
`halts p q` ("`p` halts on input `q`") whatsoever — Turing machines, oracle machines, quantum
computers, angels. No member of `P` can be the *inverter*: a program that halts on `p` exactly
when `p` does not halt on itself.

So in any model of computation where a halting decider could be turned into an inverter
(run the decider, do the opposite), there is no halting decider *inside that model*. -/
theorem no_inverter {P : Type*} (halts : P → P → Prop) :
    ¬ ∃ d : P, ∀ p, halts d p ↔ ¬ halts p p := by
  rintro ⟨d, hd⟩
  exact prop_not_fixed_point_free (halts d d) (hd d).symm

/-! ## 3. Three values: negation acquires a fixed point -/

/-- Three truth values, as in Kleene's strong three-valued logic K3. -/
inductive Three
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

namespace Three

/-- K3 negation: swaps `yes` and `no`, leaves `unknown` alone. -/
def neg : Three → Three
  | yes => no
  | no => yes
  | unknown => unknown

/-- **Yes, and:** with a third value, negation has a fixed point — exactly one, `unknown`. So the
diagonal sentence/program is no longer contradictory: it simply takes the third value. -/
theorem neg_fixed_iff (x : Three) : neg x = x ↔ x = unknown := by
  cases x <;> simp [neg]

/-- "Exclusion negation": *not definitely yes*. It treats `unknown` as a plain `no`. -/
def notDefinitelyYes : Three → Three
  | yes => no
  | no => yes
  | unknown => yes

/-- **But (revenge):** the moment the third value can be *tested* and negated two-valuedly, the
fixed point is gone again, and with it the escape. "This sentence is not definitely true" and
"this program halts iff the decider does not say `halts`" are the revenge forms. -/
theorem notDefinitelyYes_fixed_point_free : ∀ x : Three, notDefinitelyYes x ≠ x := by
  intro x; cases x <;> simp [notDefinitelyYes]

/-- Hence, by Lawvere, even a three-valued world cannot name all of its own three-valued
properties once exclusion negation is expressible. -/
theorem cantor_three {A : Type*} (e : A → A → Three) : ¬ Function.Surjective e :=
  no_naming_of_fixed_point_free notDefinitelyYes notDefinitelyYes_fixed_point_free e

end Three

/-! ## 4. Four values (Belnap): two fixed points -/

/-- Belnap's four values: a verdict is a *set of things you have been told*. -/
inductive Four
  | neither  -- told nothing             (gap)
  | yes      -- told only "true"
  | no       -- told only "false"
  | both     -- told "true" and "false"  (glut)
  deriving DecidableEq, Repr

namespace Four

/-- Belnap negation: swaps `yes`/`no`, fixes the gap and the glut. -/
def neg : Four → Four
  | neither => neither
  | yes => no
  | no => yes
  | both => both

/-- With four values negation has *two* fixed points: the gap (`neither`) and the glut (`both`).
A diagonal sentence may be parked on either. -/
theorem neg_fixed_iff (x : Four) : neg x = x ↔ x = neither ∨ x = both := by
  cases x <;> simp [neg]

end Four

/-! ## 5. Graded truth: the fixed point is one half -/

/-- In `[0,1]`-valued (fuzzy / probabilistic) semantics negation is `x ↦ 1 - x`, and its unique
fixed point is `1/2`: the liar is "exactly half true"; a calibrated forecaster facing its own
inverter can only say "50%". -/
theorem graded_neg_fixed_iff (x : ℚ) : 1 - x = x ↔ x = 1 / 2 := by
  constructor
  · intro h; linarith
  · intro h; rw [h]; norm_num

/-! ## 6. Partial values: the fixed point is the infinite loop

`Part α` is "a computation that may or may not produce an `α`". It is ordered by information:
`⊥` (never answers) lies below every answer. Computable operations can only *wait* for an
answer, so they are **monotone** in this order. -/

/-- Negation lifted to possibly-divergent booleans has exactly one fixed point: divergence.
*This* is what the "program that does the opposite of itself" actually does — it loops. -/
theorem part_not_fixed_iff (p : Part Bool) : p.map (!·) = p ↔ p = Part.none := by
  constructor
  · intro h
    refine Part.eq_none_iff.2 fun b hb => ?_
    have hb' : b ∈ p.map (!·) := by rw [h]; exact hb
    obtain ⟨b', hb'', hbb⟩ := (Part.mem_map_iff _).1 hb'
    have : b' = b := Part.mem_unique hb'' hb
    subst this
    exact bool_not_fixed_point_free b' hbb
  · rintro rfl
    simp

/-- **Yes, and (the domain-theoretic heart):** *every* monotone map on a flat domain `Part α` has
a fixed point. There is no diagonal contradiction among partial computations — which is why
programming languages with general recursion are perfectly consistent as *languages*. -/
theorem part_monotone_has_fixed_point {α : Type*} (f : Part α → Part α) (hf : Monotone f) :
    ∃ x, f x = x := by
  by_cases h : (f Part.none).Dom
  · -- `f ⊥` already answers `b`; by monotonicity `f (some b)` must still answer `b`.
    refine ⟨f Part.none, ?_⟩
    obtain ⟨b, hb⟩ : ∃ b, f Part.none = Part.some b := ⟨_, (Part.some_get h).symm⟩
    have hle : f Part.none ≤ f (Part.some b) := hf (fun _ hx => absurd hx (Part.notMem_none _))
    rw [hb] at hle ⊢
    exact Part.eq_some_iff.2 (hle b (Part.mem_some b))
  · exact ⟨Part.none, Part.eq_none_iff'.2 h⟩

/-- **But:** a monotone test can never tell "has not answered" from "has answered".
If a monotone `t` reports `false` on the silent computation `⊥`, it reports `false` on
*everything*. Detecting non-termination is not a monotone — hence not a computable — operation.
The third value is real, but it cannot be *read*. -/
theorem monotone_test_cannot_see_bottom {α : Type*} (t : Part α → Part Bool) (ht : Monotone t)
    (h0 : t Part.none = Part.some false) (x : Part α) : t x = Part.some false := by
  have hle : t Part.none ≤ t x := ht (fun _ hx => absurd hx (Part.notMem_none _))
  rw [h0] at hle
  exact Part.eq_some_iff.2 (hle false (Part.mem_some false))

/-! ## 7. "What if `zero` and `not` are secretly the same operator?"

Read literally: suppose the operator we call `not` is really a *constant* (like `zero`). A
constant map trivially has a fixed point, so Lawvere's obstruction evaporates... -/

/-- A constant operator always has a fixed point: its value. -/
theorem const_has_fixed_point {B : Type*} (z : B) : ∃ b, (fun _ : B => z) b = b := ⟨z, rfl⟩

/-- ...**but** then it is not negation. Any operator that never agrees with its input differs
from every constant operator. "Zero" and "not" cannot be the same operator in any world where
`not` actually changes things. -/
theorem fixed_point_free_ne_const {B : Type*} (n : B → B) (hn : ∀ b, n b ≠ b) (z : B) :
    n ≠ fun _ => z := fun h => hn z (by rw [h])

/-- And if we *insist* that complement has a fixed point inside a Boolean algebra, the algebra
collapses: `⊥ = ⊤`, false equals true, everything is provable. Identifying "zero" with "not"
in classical logic is not a loophole in Gödel; it is the hypothesis "consistent" failing. -/
theorem boolean_algebra_collapses {α : Type*} [BooleanAlgebra α] (x : α) (hx : xᶜ = x) :
    (⊥ : α) = ⊤ := by
  have h1 : x ⊓ xᶜ = ⊥ := inf_compl_eq_bot
  have h2 : x ⊔ xᶜ = ⊤ := sup_compl_eq_top
  rw [hx, inf_idem] at h1
  rw [hx, sup_idem] at h2
  rw [← h1, h2]

end YesAndBut
