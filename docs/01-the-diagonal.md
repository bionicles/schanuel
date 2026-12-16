# 1. The diagonal: one argument behind everything

*Lean file: [`YesAndBut/Diagonal.lean`](../YesAndBut/Diagonal.lean)*

Cantor (1891), Russell (1901), Gödel (1931), Tarski (1933) and Turing (1936) each found an
impossibility. In 1969 William Lawvere noticed they had all found the *same* one.

## The engine

> **Lawvere's fixed-point theorem** (`lawvere`). Suppose every function `A → B` has a *name* in
> `A` — there is a surjection `e : A → (A → B)`. Then **every** function `f : B → B` has a fixed
> point: some `b` with `f b = b`.

The proof is three lines and uses no axioms. Consider the function "look up what `x` says about
itself, then apply `f`": `x ↦ f (e x x)`. It has a name, call it `a`. Now ask what `a` says about
itself:

```
e a a  =  f (e a a)
```

So `e a a` is a fixed point of `f`. That is the entire diagonal argument. Everything else is
choosing `A`, `B` and `f`.

Read it backwards (`no_naming_of_fixed_point_free`):

> If some `f : B → B` has **no** fixed point, then `A` **cannot** name all its own `B`-valued
> properties.

| `A` | `B` | `f` | Conclusion | Lean |
|---|---|---|---|---|
| any set | `Bool` | `not` | no set surjects onto its own subsets (Cantor) | `cantor_bool` |
| any set | `Prop` | `¬` | the same, for arbitrary properties (Cantor, Russell) | `cantor_prop` |
| programs | "halts on" | `¬` | no program is the inverter (Turing) | `no_inverter` |
| sentences | provable | `¬` | no sentence-level truth predicate (Tarski); Gödel sentence | `truthModel_no_diagonal` |

`no_inverter` deserves a second look, because it assumes *nothing* about the machines:

```lean
theorem no_inverter {P : Type*} (halts : P → P → Prop) :
    ¬ ∃ d : P, ∀ p, halts d p ↔ ¬ halts p p
```

`P` can be Turing machines, quantum computers, machines with oracles, or anything else. In any
world where a halting decider could be converted into an inverter — run the decider, do the
opposite — there is no halting decider *inside that world*. An outside supervisor is allowed;
it just is not one of the things being supervised, and it has a halting problem of its own.

## The one fact everything rests on

All the classical results use the same `f`: negation. And they use one property of it:

> **Negation has no fixed point.** No boolean equals its own negation
> (`bool_not_fixed_point_free`). No proposition is equivalent to its own negation
> (`prop_not_fixed_point_free`).

The second proof is worth reading:

```lean
theorem prop_not_fixed_point_free (p : Prop) : ¬ (¬p ↔ p) := fun h =>
  have hnp : ¬p := fun hp => h.mpr hp hp
  hnp (h.mp hnp)
```

It never uses excluded middle. It does use the hypothesis `hp` **twice** (`h.mpr hp hp`).
That is the structural rule of *contraction*, and it is the diagonal `x ↦ (x, x)` in logical
clothing. Two lessons:

* **Intuitionistic logic does not escape.** The liar is contradictory constructively too.
* The thing to attack, if you want to attack anything, is *duplication*. Logics without
  contraction (linear logic, Łukasiewicz logic) really do tolerate self-reference. That is
  cited, not formalised here.

## So: where *does* negation have a fixed point?

This is the question that turns "find a hole" into something precise. Lawvere says the
diagonal is harmless exactly when the relevant `f` has a fixed point. So list the worlds:

| Truth values | Fixed point of negation | Lean | Who lives there |
|---|---|---|---|
| `Bool`, `Prop` | **none** | `bool_not_fixed_point_free`, `prop_not_fixed_point_free` | the yes/no decider; classical and intuitionistic logic |
| three values (yes / no / unknown) | `unknown`, and only that | `Three.neg_fixed_iff` | Kleene's K3; **halt / loop / STOP**; Kripke's theory of truth |
| four values (Belnap) | `neither` and `both` | `Four.neg_fixed_iff` | gaps *and* gluts; paraconsistent logic |
| `[0, 1]` | `1/2`, and only that | `graded_neg_fixed_iff` | fuzzy logic; a calibrated forecaster facing its own inverter |
| `Part Bool` (may never answer) | the computation that never returns | `part_not_fixed_iff` | actual programs |

**This table is the exact sense in which more than two outputs "escapes".** With a third value
the diagonal program stops being a contradiction and becomes an *example*: it is the thing that
gets the third value.

### YES, AND: among partial computations there is no paradox at all

```lean
theorem part_monotone_has_fixed_point {α : Type*} (f : Part α → Part α) (hf : Monotone f) :
    ∃ x, f x = x
```

`Part α` is "a computation that may or may not return an `α`", ordered by information: "has not
answered" lies below every answer. Programs can only *wait* for an answer, so everything a
program can do to a `Part α` is monotone. And every monotone map has a fixed point. This is why
a programming language with unrestricted recursion is perfectly consistent *as a language*:
`f(x) = not f(x)` is not a contradiction, it is a program, and what it does is loop.

### BUT: the third value cannot be read

```lean
theorem monotone_test_cannot_see_bottom (t : Part α → Part Bool) (ht : Monotone t)
    (h0 : t Part.none = Part.some false) (x : Part α) : t x = Part.some false
```

A monotone test that reports "no" on the silent computation reports "no" on *everything*. You
cannot observe that a computation has not answered; you can only observe that it has not
answered *yet*. This is the halting problem, stated without mentioning machines.

And if you add a way to read the third value — "exclusion negation", *not definitely yes* —
then that operation has no fixed point (`Three.notDefinitelyYes_fixed_point_free`) and the
diagonal argument is back (`Three.cantor_three`). Philosophers call this the **revenge
problem**: "this sentence is not true" is tamed by a third value; "this sentence is *not
definitely* true" is not.

## The picture to keep

```
            two values                         three (or more) values
   ┌───────────────────────────┐       ┌────────────────────────────────────┐
   │ negation has no fixed     │       │ negation has a fixed point         │
   │ point                     │       │                                    │
   │   ⇒ diagonal is a         │       │   ⇒ diagonal lands ON the fixed    │
   │     CONTRADICTION         │       │     point: a GAP                   │
   │   ⇒ no decider / no       │       │   ⇒ a decider exists, but must     │
   │     complete theory       │       │     sometimes say "no verdict"     │
   └───────────────────────────┘       └────────────────────────────────────┘
        "wrong somewhere"                       "silent somewhere"
          (inconsistent)                           (incomplete)
```

Gödel's dichotomy — *inconsistent or incomplete* — and the choice between a two-valued decider
that is sometimes wrong and a three-valued decider that is sometimes silent are the same
dichotomy. The next two documents make each side precise.

## Sources

* F. W. Lawvere, *Diagonal arguments and cartesian closed categories* (1969).
* N. Yanofsky, *A universal approach to self-referential paradoxes, incompleteness and fixed
  points* (2003) — a readable tour of Lawvere's theorem.
* S. Kripke, *Outline of a theory of truth* (1975) — three values plus a monotone fixed point.
* N. Belnap, *A useful four-valued logic* (1977).
