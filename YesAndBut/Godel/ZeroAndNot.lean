/-
# "What if `zero` and `not` are secretly the same operator?"

The worry: Gödel's proof numbers the symbols of a formal language — `0` gets one code, `¬` gets
another — and then does arithmetic on the codes. But maybe the separation between "zero" and
"not" is our bookkeeping, not nature's. If the two are really one thing, is the numbering off,
and does the theorem fall?

There are three ways to make the worry precise. They get three different answers.

**Reading 1 — same *symbol*.** One token is used for both `0` and `¬`.
*YES, and nothing breaks:* the language below does exactly this, and every formula still has
exactly one reading (`Formula.print_injective`), so every formula still gets its own Gödel number
(`godelNumber_injective`). What numbering needs is an unambiguous *grammar*, not distinct
tokens; an ambiguous grammar breaks it even with all-distinct tokens (`badPrint_not_injective`).
And Gödel numbers the formula *trees*, which exist whatever the ink looks like.

**Reading 2 — same *function*.** `not` behaves like the constant `zero`.
*Then it isn't negation.* See `YesAndBut.Diagonal`: a constant map has a fixed point
(`const_has_fixed_point`), a map that never agrees with its input is not constant
(`fixed_point_free_ne_const`), and a Boolean algebra in which complement has a fixed point has
`⊥ = ⊤` (`boolean_algebra_collapses`). In classical logic this reading is the hypothesis
"consistent" failing — not a hole in the proof.

**Reading 3 — same *kind of thing*.** No type separation at all: values, truth values and
operators live in one universe and anything can be applied to anything. This is the deep one.
*YES, AND:* in such a universe **every operator has a fixed point**
(`Untyped.every_operator_has_fixed_point`), including `not` — so the diagonal argument yields no
contradiction. *BUT:* for the same reason such a universe **cannot be two-valued**: there is
necessarily a value that is neither true nor false (`Untyped.no_bivalence`). The fixed point of
`not` is the computation that never returns. Type-free worlds don't refute Gödel and Turing; they
are where the third value comes from.

**Reading 4 — zero *is the mirror*.** "Zero as an operator reflects, thus negates."
*YES, and this one is simply true:* arithmetic negation is `x ↦ 0 - x`, reflection through zero
(`neg_is_zero_minus`), and zero is exactly the point the reflection leaves fixed
(`int_neg_fixed_iff`). Logical negation is `0 ^ ·`, the is-zero test (`zero_pow_is_bool_not`),
and in Lean `¬p` is *by definition* `p → False`, a function into the empty type — the type
with zero elements (`lean_not_is_arrow_into_false`, `card_arrow_into_empty`). Negation is built
out of zero. Gödel's arithmetisation relies on this; it is not thrown off by it
(`zero_pow_primrec`).
*AND:* three-valued logic **is** the world of signs `-, 0, +` with negation as reflection
(`Three.toSign_neg`, `Three.toSign_bijective`); the third value, STOP, is zero.
*BUT:* two-valued logic is that same world **with zero deleted** (`Bool.toSign_ne_zero`), and
deleting the mirror point is precisely what removes the fixed point
(`sign_neg_fixed_point_free_off_zero`). So the separation of "zero" from "not" is not a human
mistake that hides a loophole. It is the two-valued assumption itself — and Gödel and Turing
are what that assumption costs.
-/
module

public import YesAndBut.Diagonal
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Logic.Equiv.List
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

namespace YesAndBut
namespace ZeroAndNot

/-! ## Reading 1: one symbol for both -/

/-- The alphabet. There is **no** separate symbol for negation: `O` serves as both the numeral
zero and the connective "not". -/
inductive Tok
  | O  -- zero AND not
  | S  -- successor
  | E  -- equals
  | I  -- implies
  deriving DecidableEq, Repr

/-- Terms: `0`, `S t`. -/
inductive Term
  | zero
  | succ (t : Term)
  deriving DecidableEq, Repr

/-- Formulas: `a = b`, `¬φ`, `φ → ψ`. -/
inductive Formula
  | eq (a b : Term)
  | neg (φ : Formula)
  | imp (φ ψ : Formula)
  deriving DecidableEq, Repr

open Tok

/-- Writing a term down (prefix notation). Zero is written `O`. -/
def Term.print : Term → List Tok
  | .zero => [O]
  | .succ t => S :: t.print

/-- Writing a formula down (prefix notation). Negation is written `O` — the same token. -/
def Formula.print : Formula → List Tok
  | .eq a b => E :: (a.print ++ b.print)
  | .neg φ => O :: φ.print
  | .imp φ ψ => I :: (φ.print ++ ψ.print)

/-- `¬(0 = 0)` is written `O E O O`: the first `O` is "not", the other two are "zero". -/
example : (Formula.neg (.eq .zero .zero)).print = [O, E, O, O] := rfl

/-- Terms can be read back uniquely, even with arbitrary text following them. -/
theorem Term.print_unique : ∀ (a b : Term) (r r' : List Tok),
    a.print ++ r = b.print ++ r' → a = b ∧ r = r'
  | .zero, .zero, r, r', h => by simpa [Term.print] using h
  | .zero, .succ b, r, r', h => by simp [Term.print] at h
  | .succ a, .zero, r, r', h => by simp [Term.print] at h
  | .succ a, .succ b, r, r', h => by
    simp only [Term.print, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨rfl, rfl⟩ := Term.print_unique a b r r' h
    exact ⟨rfl, rfl⟩

/-- Formulas can be read back uniquely: **unique readability survives the shared token.**
Whether an `O` means "zero" or "not" is settled by *where it stands* — a formula is expected,
or a term is. -/
theorem Formula.print_unique : ∀ (φ ψ : Formula) (r r' : List Tok),
    φ.print ++ r = ψ.print ++ r' → φ = ψ ∧ r = r'
  | .eq a b, .eq a' b', r, r', h => by
    simp only [Formula.print, List.cons_append, List.cons.injEq, true_and,
      List.append_assoc] at h
    obtain ⟨rfl, h'⟩ := Term.print_unique a a' _ _ h
    obtain ⟨rfl, rfl⟩ := Term.print_unique b b' _ _ h'
    exact ⟨rfl, rfl⟩
  | .neg φ, .neg ψ, r, r', h => by
    simp only [Formula.print, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨rfl, rfl⟩ := Formula.print_unique φ ψ r r' h
    exact ⟨rfl, rfl⟩
  | .imp φ₁ φ₂, .imp ψ₁ ψ₂, r, r', h => by
    simp only [Formula.print, List.cons_append, List.cons.injEq, true_and,
      List.append_assoc] at h
    obtain ⟨rfl, h'⟩ := Formula.print_unique φ₁ ψ₁ _ _ h
    obtain ⟨rfl, rfl⟩ := Formula.print_unique φ₂ ψ₂ _ _ h'
    exact ⟨rfl, rfl⟩
  | .eq _ _, .neg _, _, _, h => by simp [Formula.print] at h
  | .eq _ _, .imp _ _, _, _, h => by simp [Formula.print] at h
  | .neg _, .eq _ _, _, _, h => by simp [Formula.print] at h
  | .neg _, .imp _ _, _, _, h => by simp [Formula.print] at h
  | .imp _ _, .eq _ _, _, _, h => by simp [Formula.print] at h
  | .imp _ _, .neg _, _, _, h => by simp [Formula.print] at h

/-- Different formulas are written differently. -/
theorem Formula.print_injective : Function.Injective Formula.print := fun φ ψ h =>
  (Formula.print_unique φ ψ [] [] (by simpa using h)).1

/-- Symbol codes. "Zero" and "not" share the code `1`. -/
def Tok.code : Tok → ℕ
  | O => 1
  | S => 2
  | E => 3
  | I => 4

theorem Tok.code_injective : Function.Injective Tok.code := by
  intro a b h
  cases a <;> cases b <;> simp_all [Tok.code]

/-- The Gödel number of a formula: encode its string of symbol codes as one natural number. -/
def godelNumber (φ : Formula) : ℕ := Encodable.encode (φ.print.map Tok.code)

/-- **The numbering is not "off".** Even though zero and not share a symbol *and* a code,
distinct formulas have distinct Gödel numbers. -/
theorem godelNumber_injective : Function.Injective godelNumber := fun _ _ h =>
  Formula.print_injective
    (List.map_injective_iff.2 Tok.code_injective (Encodable.encode_injective h))

/-- For contrast, a *bad* way to write implications: infix, without brackets. All tokens are used
with a single meaning here except the shared `O` — and yet this notation is ambiguous. -/
def Formula.badPrint : Formula → List Tok
  | .eq a b => a.print ++ E :: b.print
  | .neg φ => O :: φ.badPrint
  | .imp φ ψ => φ.badPrint ++ I :: ψ.badPrint

/-- **Ambiguity comes from the grammar, not from reusing a symbol.** `(A → B) → C` and
`A → (B → C)` are different formulas with the same bracket-free spelling. -/
theorem badPrint_not_injective : ¬ Function.Injective Formula.badPrint := by
  intro h
  let A : Formula := .eq .zero .zero
  have := @h (.imp (.imp A A) A) (.imp A (.imp A A)) (by simp [Formula.badPrint])
  simp at this

/-! ## Reading 3: one universe for values and operators -/

/-- A **type-free universe**: any element can be applied to any element (including itself), and
the two basic combinators `K` (constant) and `S` (substitution) exist. This is all it takes to
model the untyped λ-calculus: there is no separation between data, truth values and operators.
"Zero" and "not" are the same kind of thing here. -/
structure Untyped (U : Type*) where
  /-- Application: treat `f` as an operator and feed it `x`. -/
  app : U → U → U
  /-- The constant-maker. -/
  K : U
  /-- The substitution combinator. -/
  S : U
  K_spec : ∀ a b, app (app K a) b = a
  S_spec : ∀ a b c, app (app (app S a) b) c = app (app a c) (app b c)

namespace Untyped

variable {U : Type*} (W : Untyped U)

/-- **In a type-free universe every operator has a fixed point** (Curry's paradoxical
combinator). For any `f` take `D = λy. f (y y)`; then `D D = f (D D)`.

Self-application `y y` is the diagonal; no numbering is needed because nothing separates an
operator from its argument in the first place. -/
theorem every_operator_has_fixed_point (f : U) : ∃ x, W.app f x = x := by
  -- the identity `I = S K K`
  have hI : ∀ a, W.app (W.app (W.app W.S W.K) W.K) a = a := fun a => by
    rw [W.S_spec, W.K_spec]
  -- `D = S (K f) (S I I)` satisfies `D y = f (y y)`
  let I := W.app (W.app W.S W.K) W.K
  let D := W.app (W.app W.S (W.app W.K f)) (W.app (W.app W.S I) I)
  have hD : ∀ y, W.app D y = W.app f (W.app y y) := fun y => by
    simp only [D, I]
    rw [W.S_spec, W.K_spec, W.S_spec, hI]
  exact ⟨W.app D D, (hD D).symm⟩

/-- **A type-free universe cannot be two-valued.** Suppose it contains truth values `tt ≠ ff`
and an operator `not` that swaps them. Then it also contains a value that is neither:
the fixed point of `not`.

This is why Church's original type-free logic was inconsistent (Kleene–Rosser 1935) and why
every programming language with unrestricted recursion has non-terminating programs: once
"not" is just another value you can feed to itself, a third truth value is not optional. -/
theorem no_bivalence (not tt ff : U) (h1 : W.app not tt = ff) (h2 : W.app not ff = tt)
    (hne : tt ≠ ff) : ∃ x, x ≠ tt ∧ x ≠ ff := by
  obtain ⟨x, hx⟩ := W.every_operator_has_fixed_point not
  refine ⟨x, ?_, ?_⟩
  · rintro rfl
    exact hne (hx.symm.trans h1)
  · rintro rfl
    exact hne (h2.symm.trans hx)

end Untyped

end ZeroAndNot

/-! ## Reading 4: zero is the mirror

"Zero as an operator reflects, thus negates." Three precise senses in which that is true, then
the one sense in which zero and not still differ. -/

/-! ### (a) Arithmetic: negation is reflection through zero -/

/-- Negating a number is subtracting it from zero: `-x = 0 - x`. Zero, used as an operator,
*is* negation. -/
theorem neg_is_zero_minus (x : ℤ) : -x = 0 - x := (zero_sub x).symm

/-- ...and zero is exactly the point that reflection leaves fixed. Not is the motion; zero is
the axis. -/
theorem int_neg_fixed_iff (x : ℤ) : -x = x ↔ x = 0 := by omega

/-- The same in the three-element world of signs `-`, `0`, `+`. -/
theorem sign_neg_fixed_iff (s : SignType) : -s = s ↔ s = 0 := by
  cases s <;> decide

/-- **Delete zero and the fixed point is gone.** Among the non-zero signs, negation never
returns its input. -/
theorem sign_neg_fixed_point_free_off_zero (s : SignType) (hs : s ≠ 0) : -s ≠ s :=
  fun h => hs ((sign_neg_fixed_iff s).1 h)

/-- Three-valued logic, read as signs: yes is `+`, no is `-`, unknown is `0`. -/
def Three.toSign : Three → SignType
  | .yes => 1
  | .no => -1
  | .unknown => 0

/-- Three-valued negation **is** reflection through zero. -/
theorem Three.toSign_neg (x : Three) : (Three.neg x).toSign = -x.toSign := by
  cases x <;> decide

/-- The translation loses nothing: three-valued logic and the world of signs are the same
structure. -/
theorem Three.toSign_bijective : Function.Bijective Three.toSign := by
  constructor
  · intro a b h
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  · intro s
    cases s
    · exact ⟨.unknown, rfl⟩
    · exact ⟨.no, rfl⟩
    · exact ⟨.yes, rfl⟩

/-- The third value — "unknown", STOP — is zero. -/
theorem Three.toSign_eq_zero_iff (x : Three) : x.toSign = 0 ↔ x = .unknown := by
  cases x <;> decide

/-- Two-valued logic, read as signs: true is `+`, false is `-`. -/
def _root_.Bool.toSign : Bool → SignType
  | true => 1
  | false => -1

/-- Boolean negation is the same reflection... -/
theorem Bool.toSign_not (b : Bool) : (!b).toSign = -b.toSign := by
  cases b <;> decide

/-- ...but **two-valued logic is the world of signs with zero deleted.** No boolean sits on the
mirror. That, and nothing else, is why boolean negation has no fixed point — and why the
diagonal argument produces a contradiction instead of landing harmlessly on zero. -/
theorem Bool.toSign_ne_zero (b : Bool) : b.toSign ≠ 0 := by
  cases b <;> decide

/-! ### (b) Logic as arithmetic: negation is `0 ^ ·`, the is-zero test -/

/-- Raising zero to a power tests for zero: `0 ^ n` is `1` if `n = 0` and `0` otherwise. -/
theorem zero_pow_isZero (n : ℕ) : 0 ^ n = if n = 0 then 1 else 0 := by
  cases n <;> simp

/-- On the truth values `0` and `1`, "zero to the power" **is** logical negation. -/
theorem zero_pow_is_bool_not (b : Bool) : 0 ^ b.toNat = (!b).toNat := by
  cases b <;> rfl

/-- "Reflects": applied twice it does not return the original number, it flattens it to a truth
value — `0` stays `0`, everything else becomes `1`. (Double negation is a reflection onto the
two truth values.) -/
theorem zero_pow_twice (n : ℕ) : 0 ^ (0 ^ n) = if n = 0 then 0 else 1 := by
  cases n <;> simp

/-- Applied three times it equals applying it once: `¬¬¬ = ¬`. -/
theorem zero_pow_thrice (n : ℕ) : 0 ^ (0 ^ (0 ^ n)) = 0 ^ n := by
  cases n <;> simp

/-- The same law for propositions, with no excluded middle. -/
theorem not_thrice (p : Prop) : ¬¬¬p ↔ ¬p :=
  ⟨fun h hp => h fun hnp => hnp hp, fun h hnn => hnn h⟩

/-- **Gödel's arithmetisation uses exactly this.** The is-zero test is a primitive recursive
function, so "not" is available *inside* arithmetic as an operation on numbers. The numbering
is not thrown off by zero doubling as negation; it is how negation gets numbered at all. -/
theorem zero_pow_primrec : Primrec fun n : ℕ => 0 ^ n :=
  (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 1)
    (Primrec.const 0)).of_eq fun n => (zero_pow_isZero n).symm

/-! ### (c) Lean's own foundations: `¬p` is a function into the type with zero elements -/

/-- In Lean, `¬p` is *by definition* `p → False`: "from `p` you could reach the impossible".
The proof is `rfl` — there is nothing to prove; this is what negation is. -/
theorem lean_not_is_arrow_into_false (p : Prop) : (¬p) = (p → False) := rfl

/-- Counting makes the same point: the number of functions from `A` into the empty type is
`0 ^ |A|` — one if `A` is empty, none otherwise. Negation of a type is zero raised to it. -/
theorem card_arrow_into_empty (A : Type) [Fintype A] [DecidableEq A] :
    Fintype.card (A → Empty) = 0 ^ Fintype.card A := by
  rw [Fintype.card_fun, Fintype.card_empty]

/-! ### (d) BUT: negation still has no fixed point, so nothing collapses

Zero can act on a number in two ways. As a *multiplier* it annihilates; as a *base* it negates.
Only the first has a fixed point. -/

/-- Zero as multiplier: `0 * x`. It has a fixed point, `0`. -/
theorem zero_mul_fixed_point : (0 : ℕ) * 0 = 0 := rfl

/-- Zero as base: `0 ^ x`. **It has no fixed point.** `0 ^ 0 = 1 ≠ 0`, and `0 ^ n = 0 ≠ n` for
every other `n`. Building negation out of zero does not give negation a fixed point. -/
theorem zero_pow_fixed_point_free (n : ℕ) : 0 ^ n ≠ n := by
  cases n <;> simp

/-- So the two zero-operators are different functions. "Zero annihilates" and "zero negates"
are both true; they are not the same operation. -/
theorem zero_pow_ne_zero_mul : (fun n : ℕ => 0 ^ n) ≠ fun n => 0 * n := fun h => by
  have := congrFun h 0
  simp at this

/-- **What Lean does if you tell it "not is the constant-zero operator".** It does not refuse;
it derives a contradiction. `Not` cannot equal the operator that sends everything to `False`,
because `¬False` is true. -/
theorem not_ne_const_false : Not ≠ fun _ : Prop => False := fun h =>
  have h' : (¬False) = False := congrFun h False
  h'.mp not_false

/-- ...and therefore, *assuming* the identification, every proposition whatsoever becomes
provable. This is hole 1 (inconsistency), reached by a different door. -/
theorem everything_follows_if_not_is_const_false (h : Not = fun _ : Prop => False) (P : Prop) :
    P :=
  absurd h not_ne_const_false

section Renaming

/-- Lean will happily let you *call* negation `0`. Names are free. -/
local instance : Zero (Prop → Prop) := ⟨Not⟩

/-- With that name in force, `0 p` simply means `¬p`... -/
theorem negation_named_zero (p : Prop) : (0 : Prop → Prop) p ↔ ¬p := Iff.rfl

/-- ...and the operator now called `0` still has no fixed point. Renaming changes the ink, not
the theorem: Lawvere, Gödel and Turing go through word for word. -/
theorem negation_named_zero_fixed_point_free (p : Prop) : ¬ ((0 : Prop → Prop) p ↔ p) :=
  prop_not_fixed_point_free p

end Renaming

end YesAndBut
