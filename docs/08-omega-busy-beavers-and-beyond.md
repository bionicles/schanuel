# 8. Random Ω, busy beavers, and computers beyond Turing

*Lean files: [`YesAndBut/Turing/Beyond.lean`](../YesAndBut/Turing/Beyond.lean),
[`YesAndBut/Zeta.lean`](../YesAndBut/Zeta.lean)*

Six questions, in the order they were asked.

---

## 1. Why would Ω be algorithmically random? Is that pseudorandom?

It is the opposite of pseudorandom.

| | pseudorandom | algorithmically random |
|---|---|---|
| produced by | a short program from a short seed | no short program at all |
| shortest description of `n` digits | about the length of the seed | about `n` digits |
| looks random to | observers with limited time | every program, with any amount of time |
| example | the digits of π; a cryptographic generator | Ω |

The digits of π pass every statistical test anyone has tried, and a twenty-line program prints
them. That is the pseudorandom end. Algorithmic randomness means *incompressible*: the first
`n` digits cannot be produced by any program much shorter than `n` digits.

**Why Ω is incompressible.** Its digits are too useful to be compressible.

1. The first `n` digits of Ω settle halting for every program up to `n` bits
   (the counting trick, `count_pins_down_halting`).
2. Knowing which programs up to `n` bits halt, you can run them all and print a number that
   none of them outputs. That number has complexity above `n`.
3. So a program that printed the first `n` digits of Ω, plus a small fixed wrapper, prints a
   number of complexity above `n`. Such a program cannot be much shorter than `n` bits.

Step 3 is Berry's paradox again, the same argument as `chaitin_incompleteness`. Ω is random
*because* it encodes the halting problem with no redundancy. Proved here: steps 1 and the
Berry argument, in the discrete setting. Cited: the theorem itself (Chaitin 1975).

Ω is nevertheless a perfectly definite number. It is random and not arbitrary.

## 2. What does this have to do with the zeta function and −1/2?

Three precise things and a warning.

**`ζ(0) = −1/2`.** True (`zeta_at_zero`, from Mathlib). No known bearing on halting or on Ω.

**The 1/2 in the Riemann hypothesis is the axis of a mirror.**

```lean
theorem zeta_mirror_fixed_iff (s : ℂ) : 1 - (starRingEnd ℂ) s = s ↔ s.re = 1 / 2
theorem zeta_zero_mirror {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannZeta (1 - s) = 0 ↔ riemannZeta s = 0
theorem riemannHypothesis_iff_zeros_on_mirror :
    RiemannHypothesis ↔ ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      1 - (starRingEnd ℂ) s = s
```

The reflection `s ↦ 1 − s̄` leaves a point in place exactly when its real part is 1/2. Zeros in
the critical strip come in mirrored pairs. The Riemann hypothesis says every nontrivial zero
sits *on* the mirror. This is the same shape as [zero is the mirror](04-zero-and-not.md):
negation on the scale from 0 to 1 is `x ↦ 1 − x`, and its one fixed point is 1/2
(`graded_neg_fixed_iff`). The third line above is a restatement of Mathlib's definition, not
progress on the hypothesis.

**The Riemann hypothesis is a halting question.** It is equivalent to "this particular program
never halts" (Davis, Matiyasevich and Robinson 1976). The program has been written out: a
Turing machine with 744 states (Matiyasevich, O'Rear and Aaronson 2016). Goldbach's conjecture
has a 27-state machine. So RH is one bit of halting information, and a few thousand digits of the
right Ω would contain it. That is the real connection to Chaitin.

There is also a literal zeta function in this subject: Calude and Stay (2006) attach a "zeta
number" to a universal machine, a zeta-style sum over the programs that halt, and show it is
random in the same way Ω is. It is a cousin of Ω, not of Riemann's function.

**The warning.** A constant turning up in two places is not a shared cause. Nothing here
derives −1/2 or the critical line from computability, and no claim about what other groups'
repositories contain is made or checked here.

## 3. Would it take galactic compute to resolve Ω for real programs?

Worse than galactic. It is not a compute problem.

To learn `n` digits of Ω you must settle halting for every program up to `n` bits. Follow the
busy beaver numbers, which measure the same thing:

| machines with | what is known |
|---|---|
| 5 states | `BB(5) = 47,176,870`, proved in 2024, machine-checked in Coq, after about sixty years |
| 6 states | `BB(6) > 2↑↑↑5` (2025). One 6-state machine, *Antihydra*, halts or not depending on an unsolved Collatz-like problem |
| 27 states | settling it would settle Goldbach's conjecture |
| 744 states | settling it would settle the Riemann hypothesis |
| 745 states | the value cannot be proved in ZFC set theory at all, if ZFC is consistent (Riebel 2023) |

A real program is thousands of bits. Somewhere below a thousand *states* the question stops
being "how many steps?" and becomes "which axioms?". More hardware does not move that line.
(For one specially built tiny machine, exactly 64 digits of its Ω have been computed.)

## 4. How do people find busy beavers without running and waiting?

They do not wait. They **prove** that the remaining machines never halt.

```lean
theorem busyBeaver_decides {n i : ℕ} (hi : i < n) :
    Halts (ofNat Code i) ↔ guess (busyBeaver n) (ofNat Code i) = true
theorem busyBeaver_outgrows (m : ℕ → ℕ) (hm : Computable m) : ∀ N, ∃ n ≥ N, m n < busyBeaver n
theorem busyBeaver_not_computable : ¬ Computable busyBeaver
```

Knowing the busy beaver would decide halting by "run that long and look", so it outgrows every
computable function. Waiting cannot work even in principle, because you never know you have
waited long enough.

What the `BB(5)` proof did instead:

1. Enumerate every 5-state machine, pruning symmetric duplicates.
2. Run each for a while. The ones that halt are finished. About 88 million were left.
3. For each of the rest, find a **proof of non-halting**: a set of tape configurations that
   contains the start, is closed under one step, and contains no halting configuration.
   Programs called *deciders* search for such sets in a fixed shape:
   * *cyclers*: the machine returns to an exact earlier configuration;
   * *translated cyclers*: it repeats the same pattern, shifted along the tape;
   * *backward reasoning*: no configuration leads to the halt state within a few steps;
   * *finite automata reduction*: a regular language of tapes, closed under stepping, that
     excludes halting;
   * *bouncers* and counters: the tape grows in a provable arithmetic pattern.
4. Thirteen "sporadic" machines fit no decider and were proved individually.
5. Everything was checked in Coq.

Champion machines are not simulated step by step either. One proves rules such as "from this
shape, after a known number of steps, the tape has this larger shape", and then iterates the
*rules*. That is how a lower bound like `2↑↑↑5` is obtained.

The catch is the theorem from the three-valued file: any fixed family of deciders is sound and
mechanical, so it says STOP on some looping machine (`must_stop_a_looper`). At 5 states the
deciders plus thirteen hand proofs were enough. At 6 states Antihydra is waiting.

## 5. Is there a spectral, matrix-exponential way to see the limit?

For linear systems, yes: `A^t` has a closed form through the eigenvalues, so you can jump to
step `t` without taking the steps. Two facts say this does not rescue halting.

* **Even linear systems keep one question open.** The Skolem problem asks whether a linear
  recurrence ever hits exactly zero. Its decidability is unknown, beyond order 4. Spectral
  information gives growth rates. "Does it ever land exactly here" is a different kind of
  question.
* **A Turing machine is linear plus switching.** Each step is a simple affine update, chosen
  by a case split on the current symbol. Piecewise-linear maps in two dimensions already
  simulate every Turing machine (Koiran, Cosnard and Garzon 1994), and whether some product of
  a given set of 3×3 integer matrices is zero is undecidable (Paterson 1970). The hardness is
  in the switching.

The rule-acceleration in section 4 is the working version of the spectral idea: find a closed
form for a repeating piece and jump. It works machine by machine, never for all machines.

## 6. Is there a computer more general than a Turing machine?

**YES, provably — as mathematics.**

```lean
def LimitComputable (f : α → σ) : Prop :=
  ∃ g : ℕ → α → σ, Computable₂ g ∧ ∀ a, SettlesOn (fun k => g k a) (f a)

theorem limitComputable_of_computable (hf : Computable f) : LimitComputable f
theorem halting_limitComputable : LimitComputable haltsBool
theorem trial_and_error_beyond_turing : ∃ f : Code → Bool, LimitComputable f ∧ ¬ Computable f
theorem oracle_machines_beyond_turing :
    ∃ f : ℕ →. ℕ, Nat.RecursiveIn {haltingOracle} f ∧ ¬ Nat.Partrec f
```

A **trial-and-error machine** prints a guess and may change its mind finitely many times; its
answer is what it settles on. It does everything a Turing machine does, and it solves the
halting problem: guess "loops", switch to "halts" if the program stops. An **oracle machine**
is a Turing machine with a black box attached; Turing defined these himself in 1939. Both are
strictly stronger than Turing machines. So nobody is repeating Turing's model as law: stronger
models have been studied for as long as the model has existed.

**AND the first step beyond is one you have already taken.**

```lean
theorem haltCount_limitComputable : LimitComputable haltCount
```

The halting estimate with no error bar *is* a trial-and-error machine. A hypercomputer of the
first level is an ordinary computer whose answer you agree to read "at the end of time". The
whole difference between the two models is the moment at which you are allowed to look.

That also answers "what assumption did Turing make?". The assumptions are: a finite
description of the machine, finitely much information handled per step, and **an answer after
finitely many steps**. Tape shape, random access, parallelism, nondeterminism and quantum
mechanics change speed and leave the computable functions the same. Every model that goes
beyond drops one of the three:

| drops | model |
|---|---|
| answer in finite time | trial-and-error machines; infinite-time machines; computation in certain black-hole spacetimes |
| finite description | oracle machines; neural networks with arbitrary real-number weights |
| finite information per step | analog machines with infinitely precise real numbers |

**BUT the diagonal comes along, and there is no top.**

```lean
theorem limitDiagonal_not_limitComputable : ¬ LimitComputable limitDiagonal
theorem no_inverter (halts : P → P → Prop) : ¬ ∃ d : P, ∀ p, halts d p ↔ ¬ halts p p
```

Trial-and-error machines have their own diagonal question, and no trial-and-error machine
answers it. The second theorem says the same for *any* model in which programs can be handed
to programs. A halting oracle has a halting problem of its own, whose oracle has another, and
so on without end. The difficulty was never Turing's particular machine. It is
self-application, and every model strong enough to be interesting has it.

**Is there a first step?** Not a unique one. Between "computable" and "the halting oracle"
there are infinitely many intermediate strengths (Friedberg and Muchnik 1956–57), densely
ordered among the listable sets (Sacks 1964). The halting oracle is the first *natural* step,
and it is exactly trial-and-error computation (Shoenfield 1959).

**Can one be built?** That is physics, and nothing here settles it. Every proposal so far
needs an actual infinity: infinite time, infinite precision, or an uncomputable number built
into the device. Finite precision and noise remove the second and third. No experiment has
produced a function outside Turing's class.

## What is and is not formalised

* **Proved here:** the busy beaver theorems; that trial-and-error machines and oracle machines
  strictly extend Turing machines; that the halting count is computable in the limit; the
  diagonal for trial-and-error machines; `ζ(0) = −1/2` (Mathlib), the mirror characterisation of
  the critical line, the pairing of zeros in the strip, the restatement of RH.
* **The busy beaver here** is the settling time for the first `n` programs in Mathlib's
  enumeration. Radó's function counts Turing machines by number of states. Same theorems,
  different numbers; the values `BB(5)` and so on are Radó's and are cited.
* **Cited:** everything in the tables of sections 3 and 6, the randomness of Ω, the
  equivalence of RH with a halting question, Shoenfield's limit lemma, the Skolem problem and
  the results on matrices and piecewise-linear maps.

## Sources

* bbchallenge collaboration, *Determination of the fifth Busy Beaver value* (2025),
  [arXiv:2509.12337](https://arxiv.org/abs/2509.12337); [wiki: BB(5)](https://wiki.bbchallenge.org/wiki/BB(5)),
  [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Antihydra](https://wiki.bbchallenge.org/wiki/Antihydra).
* S. Aaronson, [*BusyBeaver(6) is really quite large*](https://scottaaronson.blog/?p=8972) (2025);
  *The Busy Beaver Frontier* (2020).
* A. Yedidia, S. Aaronson, *A relatively small Turing machine whose behavior is independent of
  set theory* (2016), [arXiv:1605.04343](https://arxiv.org/abs/1605.04343); J. Riebel (2023) for 745 states.
* C. S. Calude, M. A. Stay, *Natural halting probabilities, partial randomness, and zeta
  functions*, Information and Computation 204 (2006), [arXiv:cs/0606033](https://arxiv.org/abs/cs/0606033).
* G. J. Chaitin, *A theory of program size formally identical to information theory* (1975).
* A. M. Turing, *Systems of logic based on ordinals* (1939) — oracle machines.
* H. Putnam, *Trial and error predicates* (1965); E. M. Gold, *Limiting recursion* (1965);
  J. Shoenfield, *On degrees of unsolvability* (1959).
* R. Friedberg (1957), A. Muchnik (1956); G. Sacks, *The recursively enumerable degrees are
  dense* (1964).
* M. Paterson, *Unsolvability in 3×3 matrices* (1970); P. Koiran, M. Cosnard, M. Garzon,
  *Computability with low-dimensional dynamical systems* (1994).
* R. Gandy, *Church's thesis and principles for mechanisms* (1980).
