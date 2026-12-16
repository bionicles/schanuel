/-
# Where Gödel does not reach: complete theories that really exist

`YesAndBut.Godel.Incompleteness` shows that incompleteness needs the system to be *expressive*:
able to describe what programs do (equivalently: able to define the natural numbers with both
addition and multiplication). The toy system `Holes.tiny` escapes by being too weak. That is not
only a toy phenomenon. Honest, useful mathematical theories escape the same way.

**YES, AND (machine-checked, from Mathlib):**

* the theory of dense linear orders without endpoints — the order structure of ℚ or ℝ — is
  **complete** (`dense_linear_orders_complete`);
* the theory of algebraically closed fields of a fixed characteristic — the algebra of ℂ — is
  **complete** (`algebraically_closed_fields_complete`).

Every sentence in those languages is settled by the axioms. No Gödel sentence, no independence.

**AND (classical theorems, cited — not formalised in this repository):**

* Presburger 1929: arithmetic of ℕ with `+` only is complete and decidable.
* Tarski 1951: the first-order theory of the real numbers with `+` and `×` (real closed
  fields, hence also Euclidean geometry) is complete and decidable.
* Macintyre–Wilkie 1996: the theory of the reals with `+`, `×` and `exp` is decidable
  **if Schanuel's conjecture is true**. (The reals with `exp` cannot define the integers —
  Wilkie's o-minimality theorem — so Gödel does not apply; whether the theory is *decidable*
  hangs on a famous open problem in transcendental number theory.)

**BUT:** each of these escapes by *not being able to say what a natural number is*. Add one
function too many and the integers become definable — in the reals with `sin`, they are the
solutions of `sin (π·x) = 0` — and incompleteness is back in full. A continuous universe is not
automatically a Gödel-free one: what matters is whether it can *count*.
-/
module

public import Mathlib.ModelTheory.Order
public import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed

@[expose] public section

namespace YesAndBut

open FirstOrder

/-- **Dense linear orders without endpoints are complete.** Every first-order statement about
"an order like the rationals" is either a consequence of the axioms or refuted by them. -/
theorem dense_linear_orders_complete : Language.order.dlo.IsComplete :=
  Language.dlo_isComplete

/-- **Algebraically closed fields of fixed characteristic are complete.** For characteristic `0`
this is the first-order theory of the complex numbers with `+` and `×`: every such statement is
decided by the field axioms plus "every polynomial has a root". -/
theorem algebraically_closed_fields_complete {p : ℕ} (hp : p.Prime ∨ p = 0) :
    (Language.Theory.ACF p).IsComplete :=
  Field.ACF_isComplete hp

/-- In particular: the first-order theory of the complex field is complete. -/
theorem complex_field_theory_complete : (Language.Theory.ACF 0).IsComplete :=
  algebraically_closed_fields_complete (Or.inr rfl)

end YesAndBut
