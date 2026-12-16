# 3. Gödel: incompleteness, consistency, and the three real holes

*Lean files: [`Godel/Incompleteness.lean`](../YesAndBut/Godel/Incompleteness.lean) ·
[`Godel/Second.lean`](../YesAndBut/Godel/Second.lean) ·
[`Godel/Escapes.lean`](../YesAndBut/Godel/Escapes.lean)*

Two theorems usually travel together under names like "the incompleteness result" or "the
inconsistency result":

* **First theorem.** A formal system strong enough to do arithmetic is either inconsistent or
  incomplete: there is a sentence it can neither prove nor refute.
* **Second theorem.** Such a system, if consistent, cannot prove its own consistency.

Both are proved here in a form that isolates exactly what they need.

---

## 3.1 The first theorem

A **formal system** is stripped to the bone: a set `S` of sentences, a predicate `Provable`,
and a negation. Four properties matter.

| Property | Meaning | Lean |
|---|---|---|
| **effective** | a machine can list all theorems; negating a sentence is computable | `FormalSystem.Effective` |
| **consistent** | nothing is both provable and refutable | `FormalSystem.Consistent` |
| **expressive** | the system can state "program `c` outputs 0", proves it when true, refutes it when `c` outputs 1 | hypotheses `h0`, `h1` of `godel_rosser` |
| **complete** | every sentence is provable or refutable | `FormalSystem.Complete` |

> **YES.** The four are incompatible.
>
> ```lean
> theorem godel_rosser (hE : T.Effective) (hcons : T.Consistent) (φ : Code → S)
>     (hφ : Computable φ)
>     (h0 : ∀ c : Code, c.eval 0 = Part.some 0 → T.Provable (φ c))
>     (h1 : ∀ c : Code, c.eval 0 = Part.some 1 → T.Provable (T.neg (φ c))) :
>     ∃ c, T.Independent (φ c)
> ```
>
> An effective, consistent, expressive system has a sentence it can neither prove nor refute.
> This is **Rosser's** strong form: only consistency is assumed, not that the system proves
> only truths.

**Why it is true, in one paragraph.** An effective, consistent, complete system would be
*decidable*: to settle a sentence, list theorems until it or its negation appears
(`decidable_of_complete`). If the system is also expressive, that decision procedure would
separate the programs that output 0 from the programs that output 1. But no algorithm
separates those two sets (`recursively_inseparable`): the program that asks the supposed
separator about itself and outputs the opposite defeats it. Incompleteness is the halting
problem, seen from inside logic. This route to Gödel's theorem is due to Kleene and Turing.

> **YES, a true-but-unprovable sentence.** If the system proves only *true* statements of the
> form "program `c` never halts", then some true statement of that form is unprovable.
> `godel_first_true_but_unprovable`
>
> This is the version people quote. Note how concrete the unprovable truths are: not exotic
> self-referential sentences, but "this particular program runs forever".

> **YES.** And no algorithm decides which sentences are theorems (Church's negative solution to
> Hilbert's *Entscheidungsproblem*). `provability_undecidable`

### AND: the three holes

Drop any one of the four properties and the other three are jointly satisfiable. Each case is
a theorem, with an explicit system.

**Hole 1 — give up consistency.**
The system that proves everything is effective, complete, and "expresses" whatever you like
(`everythingProvable_spec`). **But** it is useless: a proof in it tells you nothing.

**Hole 2 — give up effectiveness.**
Take as "provable" exactly the *true* sentences about halting. This system is consistent
(`truth_consistent`) and complete (`truth_complete`). **But** no machine can list its theorems
(`truth_not_effective`). "True Arithmetic" is a perfectly good complete theory; it is just not
a *formal system* anyone can use, because you cannot recognise its axioms.

**Hole 3 — give up expressiveness.**
A theory too weak to describe programs can be effective, consistent *and* complete
(`tiny_spec`), **but** then it provably cannot express what programs do
(`tiny_not_expressive`). This is the interesting hole, because it is inhabited by real
mathematics.

| Theory | Complete? | Status |
|---|---|---|
| Dense linear orders (the order of ℚ or ℝ) | **yes** | machine-checked: `dense_linear_orders_complete` |
| Algebraically closed fields of fixed characteristic (the algebra of ℂ) | **yes** | machine-checked: `algebraically_closed_fields_complete`, `complex_field_theory_complete` |
| ℕ with `+` only (Presburger 1929) | yes, and decidable | cited |
| ℝ with `+`, `×` — also Euclidean geometry (Tarski 1951) | yes, and decidable | cited |
| ℝ with `+`, `×`, `exp` (Macintyre–Wilkie 1996) | decidable **if Schanuel's conjecture holds** | cited; open |
| ℝ with `+`, `×`, `sin` | **no** | cited: the integers are the solutions of `sin(πx) = 0` |
| ℕ with `+`, `×` (Peano Arithmetic) | **no** | Gödel |

The pattern in that table is the whole story of hole 3. A theory escapes Gödel **exactly when
it cannot define the natural numbers** with both addition and multiplication — when it cannot
*count*. The real numbers with `+` and `×` cannot pick out the integers, so their theory is
complete and decidable. Add `exp`, and you still cannot (Wilkie's o-minimality theorem), so
Gödel still does not apply — and whether the theory is decidable comes down to Schanuel's
conjecture, an open problem in transcendental number theory. Add `sin`, whose zeros are evenly
spaced, and the integers appear; incompleteness returns in full.

So a continuous universe is not automatically a Gödel-free one. What matters is whether it
contains a ruler with evenly spaced marks.

## 3.2 The second theorem

Following Hilbert–Bernays and Löb, everything about coding is abstracted away. Assume a logic
with implication and an operator `□A`, read "`A` is provable", such that:

| | | |
|---|---|---|
| **D1** | if `⊢ A` then `⊢ □A` | the system can check its own proofs |
| **D2** | `⊢ □(A → B) → □A → □B` | it knows it can use modus ponens |
| **D3** | `⊢ □A → □□A` | it knows D1 |
| **Diagonal** | for each `A` there is `L` with `⊢ L ↔ (□L → A)` | self-reference |

> **YES. Löb's theorem.** If `⊢ □A → A` then `⊢ A`.
>
> ```lean
> theorem lob (A : F) (hdiag : T.HasLobSentence A) (h : T.Pr (T.imp (T.box A) A)) : T.Pr A
> ```
>
> A system can prove "if `A` is provable then `A` is true" only for the `A` it can prove
> outright. It can trust its own proofs only when it does not need to.

> **YES. Gödel's second theorem.** Put `A = ⊥`. "I am consistent" is the sentence `□⊥ → ⊥`.
> If the system proves it, Löb gives `⊢ ⊥`.
>
> ```lean
> theorem godel_second (hdiag : T.HasLobSentence T.bot) (hcons : T.Consistent) : ¬ T.Pr T.Con
> ```

> **YES.** The Gödel sentence "I am not provable" is unprovable if the system is consistent
> (`godel_sentence_unprovable`) and unrefutable if `□` is truthful
> (`godel_sentence_unrefutable`).

> **AND.** The proofs of `lob` and `godel_second` use only `→`, modus ponens, and the two
> axiom schemes K and S: *minimal implicational logic*. No excluded middle, no double
> negation, not even "from falsehood, anything". Lean confirms they depend on **no axioms**.
> Retreating to intuitionistic or minimal logic is not a way out.

> **BUT.** Self-reference is load-bearing. Interpret formulas as propositions, "provable" as
> "true" and `□A` as `A`. This model satisfies D1, D2, D3, is consistent
> (`truthModel_consistent`) and asserts its own consistency (`truthModel_proves_con`). The
> only hypothesis it violates is the diagonal lemma:
>
> ```lean
> theorem truthModel_no_diagonal : ¬ truthModel.HasLobSentence truthModel.bot
> ```
>
> Truth obeys every law of provability; truth just cannot refer to itself. This is Tarski's
> undefinability theorem in miniature, and it locates the exact ingredient Gödel's proof
> consumes.

*Published ways around the second theorem, not formalised here:*

* **Change what "provable" means** (Feferman 1960). With a non-standard but extensionally
  correct proof predicate, a system *can* prove the corresponding consistency statement. The
  second theorem is about a particular, natural way of expressing consistency.
* **Weaken the arithmetic** (Willard 2001). Systems that cannot prove multiplication is total
  can prove their own consistency without contradiction. They pay with hole 3.
* **Prove it from outside** (Gentzen 1936). The consistency of Peano Arithmetic follows from
  induction up to the ordinal ε₀. The proof is fine; it just uses a principle Peano Arithmetic
  does not have.

## 3.3 Gödel and Turing are one theorem

| Turing | Gödel |
|---|---|
| a yes/no decider | a complete theory |
| is wrong on some program | is inconsistent |
| a halt / loop / STOP decider | an incomplete theory |
| never lies (sound) | is consistent |
| must say STOP on some halter and some looper (`must_stop_a_halter`, `must_stop_a_looper`) | has an undecidable sentence (`godel_rosser`) |
| every decider can be improved (`no_best_decider`) | add the Gödel sentence as an axiom and get a stronger theory — with a new Gödel sentence |
| the set of programs `H` gets wrong is undecidable (`wrong_set_undecidable`) | the set of theorems is undecidable (`provability_undecidable`) |
| halting is semi-decidable, looping is not | theorems can be listed, non-theorems cannot |

Being asked for a third output in the halting problem and being asked to accept undecidable
sentences in arithmetic are the same request. "STOP" is what incompleteness is called when the
system is a program.

## Sources

* K. Gödel, *Über formal unentscheidbare Sätze der Principia Mathematica und verwandter
  Systeme I* (1931).
* J. B. Rosser, *Extensions of some theorems of Gödel and Church* (1936).
* S. C. Kleene, *A symmetric form of Gödel's theorem* (1950).
* M. H. Löb, *Solution of a problem of Leon Henkin* (1955).
* A. Tarski, *A decision method for elementary algebra and geometry* (1951).
* A. Macintyre, A. Wilkie, *On the decidability of the real exponential field* (1996).
* S. Feferman, *Arithmetization of metamathematics in a general setting* (1960).
* D. Willard, *Self-verifying axiom systems, the incompleteness theorem and related reflection
  principles* (2001).
* The Lean `Foundation` project (FormalizedFormalLogic) formalises the arithmetisation that is
  taken as a hypothesis here.
