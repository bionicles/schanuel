# 4. "What if zero and not are secretly the same operator?"

*Lean files: [`Godel/ZeroAndNot.lean`](../YesAndBut/Godel/ZeroAndNot.lean) ·
[`Diagonal.lean`](../YesAndBut/Diagonal.lean)*

**The worry.** Gödel's proof assigns numbers to symbols — `0` gets one code, `¬` gets another —
and then does arithmetic on the codes. That presumes "zero" and "not" are different things.
Suppose the universe does not respect that separation. Is the numbering off? Does the theorem
still stand?

It is a good question, and "the same operator" can mean four different things. Each gets a
theorem. The fourth — *zero is the mirror that negation reflects through* — is the one where
the intuition is simply correct.

---

## Reading 1: the same *symbol*

One token on the page does double duty as the numeral `0` and the connective `¬`.

The file defines exactly such a language. The alphabet has four tokens, `O S E I`; there is
**no** separate negation sign. `O` is zero *and* not:

```lean
def Term.print : Term → List Tok
  | .zero => [O]
  | .succ t => S :: t.print

def Formula.print : Formula → List Tok
  | .eq a b => E :: (a.print ++ b.print)
  | .neg φ => O :: φ.print          -- the same token
  | .imp φ ψ => I :: (φ.print ++ ψ.print)
```

So `¬(0 = 0)` is spelled `O E O O`. First `O`: not. The other two: zero.

> **YES — nothing breaks.** Every string has at most one reading, so distinct formulas still
> get distinct Gödel numbers, even with one shared symbol *and* one shared code.
>
> ```lean
> theorem Formula.print_injective : Function.Injective Formula.print
> theorem godelNumber_injective : Function.Injective godelNumber
> ```
>
> Whether an `O` means "zero" or "not" is settled by where it stands: a formula is expected
> there, or a term is.

> **AND.** What the numbering needs is an unambiguous *grammar*, not distinct tokens. Write
> implication infix without brackets and the notation becomes ambiguous even though no symbol
> is reused for that purpose: `(A → B) → C` and `A → (B → C)` get the same spelling.
> `badPrint_not_injective`

> **AND.** Gödel's argument numbers formulas as *trees*, not as ink. Any injective, computable
> assignment of numbers works; all reasonable ones are computably inter-translatable. And the
> undecidability results do not need a numbering of programs at all:
> `exists_program_with_undecidable_halting_set` exhibits one fixed program whose set of halting
> inputs is undecidable.

So on this reading the numbering is not off. The theorem does not notice.

## Reading 2: the same *function*

`not` behaves like the constant `zero`: whatever you feed it, out comes the same thing.

> **YES**, a constant operator has a fixed point — its value (`const_has_fixed_point`) — so
> Lawvere's obstruction disappears.

> **BUT** then it is not negation. An operator that never agrees with its input is different
> from every constant operator.
>
> ```lean
> theorem fixed_point_free_ne_const {B : Type*} (n : B → B) (hn : ∀ b, n b ≠ b) (z : B) :
>     n ≠ fun _ => z
> ```

> **BUT** and if you insist that complement has a fixed point inside classical logic, the
> logic collapses:
>
> ```lean
> theorem boolean_algebra_collapses {α : Type*} [BooleanAlgebra α] (x : α) (hx : xᶜ = x) :
>     (⊥ : α) = ⊤
> ```
>
> False equals true and every sentence is provable. That is Gödel's hole 1 — the hypothesis
> "consistent" failing — not a flaw in the proof. The same holds without excluded middle:
> `prop_not_fixed_point_free` is constructive.

There are logics that tolerate a sentence equivalent to its own negation without collapsing:
three-valued (the sentence is *neither*), paraconsistent (it is *both*), graded (it is *half*
true). They are in [the diagonal](01-the-diagonal.md). In each, the diagonal sentence is no
longer a counterexample to consistency; it is simply an inhabitant of the extra value. Which
brings us to the reading that matters.

## Reading 3: the same *kind of thing*

No separation of types at all. Numbers, truth values and operators live in one universe, and
anything may be applied to anything — including to itself. In such a world "zero" and "not"
are the same sort of object, and the distinction between an operator and its argument, which
Gödel numbering works so hard to bridge, is not there to begin with.

This is not a fantasy universe. It is the untyped λ-calculus, and all it takes is application
plus two combinators:

```lean
structure Untyped (U : Type*) where
  app : U → U → U
  K : U
  S : U
  K_spec : ∀ a b, app (app K a) b = a
  S_spec : ∀ a b c, app (app (app S a) b) c = app (app a c) (app b c)
```

> **YES, AND.** In a type-free universe **every operator has a fixed point.**
>
> ```lean
> theorem every_operator_has_fixed_point (f : U) : ∃ x, W.app f x = x
> ```
>
> The proof *is* the diagonal: take `D = λy. f (y y)`; then `D D = f (D D)`. Self-application
> `y y` plays the role of "the sentence talking about its own code" — with no code needed.
>
> So `not` has a fixed point too. The diagonal argument yields no contradiction here. On this
> reading the intuition is right: merge the kinds and the paradox has nowhere to stand.

> **BUT.** For the very same reason, such a universe **cannot be two-valued.**
>
> ```lean
> theorem no_bivalence (not tt ff : U) (h1 : W.app not tt = ff) (h2 : W.app not ff = tt)
>     (hne : tt ≠ ff) : ∃ x, x ≠ tt ∧ x ≠ ff
> ```
>
> If it contains truth values `tt ≠ ff` and an operator swapping them, it contains something
> that is neither: the fixed point of `not`.

What *is* that third thing? Computationally it is the evaluation that never finishes:
`not (not (not (…)))`. `part_not_fixed_iff` says precisely this — among possibly-divergent
booleans, the one and only fixed point of negation is divergence.

History ran this experiment. Church's original 1932 logic was type-free in just this way, and
Kleene and Rosser showed in 1935 that it was inconsistent. What survived was the computational
core, the λ-calculus — a consistent theory of *computation* in which the paradoxical sentence
became the non-terminating program. Curry's paradox (1942) is the same phenomenon with
implication in place of negation.

## Reading 4: zero *is the mirror*

"Zero as an operator reflects, thus negates." Taken at face value, this is true three times
over.

**In arithmetic.** Negating a number is subtracting it from zero, which is reflecting it
through zero. And zero is exactly the point the reflection leaves where it was.

```lean
theorem neg_is_zero_minus (x : ℤ) : -x = 0 - x
theorem int_neg_fixed_iff (x : ℤ) : -x = x ↔ x = 0
```

Not is the motion. Zero is the axis.

**In logic done with numbers.** On the truth values 0 and 1, negation is "zero to the power":
`0 ^ 0 = 1` and `0 ^ 1 = 0`. It is the is-zero test. C programmers write it `!x`.

```lean
theorem zero_pow_is_bool_not (b : Bool) : 0 ^ b.toNat = (!b).toNat
theorem zero_pow_thrice (n : ℕ) : 0 ^ (0 ^ (0 ^ n)) = 0 ^ n        -- ¬¬¬ = ¬
theorem zero_pow_primrec : Primrec fun n : ℕ => 0 ^ n
```

The last line matters for the "numbering could be off" worry. The is-zero test is a primitive
recursive function, which is what lets Gödel express "not" *inside* arithmetic in the first
place. His numbering does not depend on zero and not being unrelated. It depends on negation
being computable from zero.

**In Lean's own foundations.** `¬p` is not a primitive. It is *defined* as `p → False`, a
function from `p` into the proposition with no proofs — the type with zero elements.

```lean
theorem lean_not_is_arrow_into_false (p : Prop) : (¬p) = (p → False) := rfl
theorem card_arrow_into_empty (A : Type) [Fintype A] [DecidableEq A] :
    Fintype.card (A → Empty) = 0 ^ Fintype.card A
```

The proof of the first is `rfl`: there is nothing to prove. The second counts it: the number of
functions from `A` into the empty type is `0 ^ |A|`. Negation is zero raised to a power, here
too.

So: yes. Negation is built out of zero, everywhere you look.

### AND: three-valued logic is the world of signs

Put the pieces together. Read *yes* as `+`, *no* as `−`, *unknown* as `0`.

```lean
theorem Three.toSign_neg (x : Three) : (Three.neg x).toSign = -x.toSign
theorem Three.toSign_bijective : Function.Bijective Three.toSign
theorem Three.toSign_eq_zero_iff (x : Three) : x.toSign = 0 ↔ x = .unknown
```

Three-valued logic and the signs `−, 0, +` are the same structure, with negation as reflection
through zero. The third value — "unknown", the verdict STOP, the program that never returns —
**is zero**: the point on the mirror.

### BUT: two-valued logic is that world with zero deleted

```lean
theorem Bool.toSign_ne_zero (b : Bool) : b.toSign ≠ 0
theorem sign_neg_fixed_point_free_off_zero (s : SignType) (hs : s ≠ 0) : -s ≠ s
```

True is `+`, false is `−`, and *nothing sits on the mirror*. Remove the mirror point and the
reflection has no fixed point left. That is the entire reason the diagonal argument produces a
contradiction in two-valued logic instead of landing harmlessly on zero.

So the separation is real, but it is not where it first appears. Humans did not falsely
separate zero from not. Two-valued logic *removes zero from the space of truth values*, and
Gödel and Turing are what that removal costs. Put zero back and you are in the three-valued
world, where the price is paid differently: some questions get the answer zero.

### What Lean does if you force them to be the same function

Three experiments. The first and third are runnable as
[`experiments/ZeroIsNot.lean`](../experiments/ZeroIsNot.lean) (`lake env lean experiments/ZeroIsNot.lean`),
kept outside the library because it adds an inconsistent axiom on purpose.

**Ask.** `example : Not = 0 := rfl` is rejected before any proof is attempted:

```
failed to synthesize instance of type class
  OfNat (Prop → Prop) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where
the expected type is  Prop → Prop
```

Lean has no idea what `0` means as an operator on propositions, because nobody has said.

**Say what it means, as a name.** Declare that, for operators on propositions, `0` shall mean
`Not`. Lean accepts this without complaint, and nothing changes:

```lean
local instance : Zero (Prop → Prop) := ⟨Not⟩
theorem negation_named_zero (p : Prop) : (0 : Prop → Prop) p ↔ ¬p := Iff.rfl
theorem negation_named_zero_fixed_point_free (p : Prop) : ¬ ((0 : Prop → Prop) p ↔ p)
```

The operator now called `0` still has no fixed point, and every theorem in this repository
goes through word for word. Names are ink.

**Say what it means, as a function.** Assert that `Not` is the operator "zero" in the other
sense, the one that sends everything to `False`. Lean does not refuse. It derives a
contradiction, because `¬False` is true and the constant operator says it is false:

```lean
theorem not_ne_const_false : Not ≠ fun _ : Prop => False
theorem everything_follows_if_not_is_const_false
    (h : Not = fun _ : Prop => False) (P : Prop) : P
```

Add it as an axiom anyway and Lean will check your file — and prove `1 = 2` from it. Run that
experiment and the audit names the culprit:

```
'one_eq_two' depends on axioms: [zero_is_not]
```

That is hole 1: an inconsistent system proves everything, so it has no undecidable sentences.
Gödel's theorem is not refuted. Its hypothesis "consistent" is.

The distinction underneath all three: zero can act on a number as a *multiplier* or as a
*base*. `0 * x` annihilates and has a fixed point. `0 ^ x` negates and has none
(`zero_pow_fixed_point_free`, `zero_pow_ne_zero_mul`). Both are "zero as an operator". Only one
of them is negation.

## The upshot

| Reading | Does Gödel/Turing fall? | What actually happens |
|---|---|---|
| same symbol | no | numbering is unaffected |
| same function | no | consistency is what fails (hole 1) |
| same kind | no | the contradiction disappears and a **third value** appears in its place |
| zero is the mirror | no — and here the intuition is right | negation *is* reflection through zero; two-valued logic is the world with zero removed; the third value is zero |

Merging "zero" and "not" does not open a hole in the theorems. On its strongest reading it
*derives* them from the other direction. Gödel and Turing say: *in a two-valued world, some
questions have no answer.* The type-free universe says: *in a world with self-application,
there cannot be only two values.* Those are one statement read in two directions, and the
value "no answer" — an undecidable sentence, a program that never halts, the verdict STOP — is
the same object in both.

## About "the universe"

Everything above is mathematics. Whether physical reality is typed, two-valued, or able to
count is a different kind of question, and nothing in this repository settles it. Three things
can be said honestly.

* **What would matter** is not whether nature distinguishes zero from not, but whether nature
  can *compute*: store unboundedly many distinguishable states and iterate a rule on them. If
  it can, the theory of that universe is expressive in Gödel's sense, and the theorems apply
  to anyone reasoning inside it.
* **There is evidence that it does matter physically.** Cubitt, Perez-Garcia and Wolf (2015)
  proved that whether a quantum many-body system has a spectral gap is undecidable — by
  encoding the halting problem into a Hamiltonian. That is a published theorem about idealised
  infinite systems, not an experiment.
* **Hypercomputation is speculation.** Proposals that exotic spacetimes or infinite-precision
  physics could decide halting exist in the literature. None is established, and by
  `no_inverter` any such device would face a halting problem of its own.

## Sources

* A. Church, *A set of postulates for the foundation of logic* (1932–33).
* S. C. Kleene, J. B. Rosser, *The inconsistency of certain formal logics* (1935).
* H. B. Curry, *The inconsistency of certain formal logics* (1942).
* T. Cubitt, D. Perez-Garcia, M. Wolf, *Undecidability of the spectral gap* (2015).
