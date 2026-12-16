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
-/
module

public import YesAndBut.Diagonal
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Logic.Equiv.List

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
end YesAndBut
