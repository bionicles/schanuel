# 9. Why ZFC cannot prove a busy beaver value, and how to build a better computer

*Lean files: [`YesAndBut/Godel/Second.lean`](../YesAndBut/Godel/Second.lean),
[`YesAndBut/Turing/Beyond.lean`](../YesAndBut/Turing/Beyond.lean),
[`YesAndBut/Turing/Finite.lean`](../YesAndBut/Turing/Finite.lean)*

---

## Part 1. Why can't ZFC prove the value of BB(745)?

Because proving it would amount to ZFC proving its own consistency, and Gödel's second theorem
forbids that.

The value exists. `BB(745)` is one specific whole number, and ZFC proves that there is such a
number. What ZFC cannot do is prove *which* number it is. Four steps:

1. **Someone built the machine.** There is an explicit Turing machine `Z` with 745 states that
   lists every proof in ZFC, one after another, and halts if it ever finds a proof of a
   contradiction. (Yedidia and Aaronson built the first one, with 7,910 states, in 2016;
   O'Rear got it to 748 and Riebel to 745.)
2. **`Z` never halts, if ZFC is consistent.** That is what consistent means.
3. **A proof of the value would be a proof of consistency.** Suppose ZFC proved
   "`BB(745) = N`" for some particular `N`. Running `Z` for `N` steps is a finite calculation,
   and ZFC can verify finite calculations. So ZFC would see that `Z` has not halted within `N`
   steps, and since no 745-state machine halts later than `BB(745)`, it would conclude that `Z`
   never halts. That conclusion is the sentence "ZFC is consistent".
4. **Gödel's second theorem.** A consistent system cannot prove its own consistency.

The logical skeleton is three lines of Lean, and it uses no axioms at all:

```lean
theorem unprovable_of_implies_con (hdiag : T.HasLobSentence T.bot) (hcons : T.Consistent) {A : F}
    (h : T.Pr (T.imp A T.Con)) : ¬ T.Pr A
```

*If a system proves "A implies I am consistent", it does not prove A.* Take `A` to be
"`BB(745) = N`". Steps 1 and 3 are the claim that ZFC proves the implication; they are cited,
not formalised here.

### It is not about ZFC

Add a stronger axiom, such as the existence of an inaccessible cardinal, and the new system
proves that ZFC is consistent and can deal with `Z`. But the new system has a machine of its
own that searches *its* proofs for a contradiction. The cut-off moves. It never goes away:

```lean
theorem busyBeaver_proved_finitely_often (P : ℕ × ℕ → Prop) (hP : REPred P)
    (sound : ∀ n v, P (n, v) → v = busyBeaver n) : {n | ∃ v, P (n, v)}.Finite
```

Any proof system that a machine can run and that is never wrong proves the busy beaver value
for **finitely many** `n`. Not "finitely many so far". Finitely many, ever.

Two cautions. 745 is where independence is *known* to have set in; the true threshold is
probably far lower, and nobody knows where. And "hard" is not "independent": the 6-state
machine Antihydra is unsolved, but nothing suggests ZFC cannot settle it.

---

## Part 2. How would you build a better computer than the RAM or tape machine?

Start with a correction that changes the question: **nobody has ever built a tape machine.**

### YES: every machine that has been built has a decidable halting problem

A real computer has finitely many possible states. For such a machine:

```lean
theorem halts_within_card [Fintype S] {step : S → Option S} {s : S} (h : Halts step s) :
    run step (Fintype.card S + 1) s = none
theorem decideHalts_correct [Fintype S] (step : S → Option S) (s : S) :
    decideHalts step s = true ↔ Halts step s
```

If it halts at all, it halts within (number of states + 1) ticks. A longer run must revisit a
state, and a machine that revisits a state is in a loop. So halting is decided by running the
machine next to a counter. Lean executes the decider on two three-bit machines
(`counter_halts`, `spinner_loops`).

The diagonal argument does not object, because the decider is allowed to be *bigger* than the
machine it judges.

### AND: so "a better computer" is real, and you know how to build it

Add memory. A machine with more memory can settle every question about a machine with less.
That is a strict, provable improvement (in complexity theory it is the space hierarchy
theorem), and it is the one direction in which computers have in fact been getting better.

The tape machine is what you reach if you never stop adding memory. It is the top of the
ladder of buildable machines, not the bottom rung of some further ladder. Asking for a machine
better than the tape machine is asking to improve on something whose defining feature —
unlimited memory and unlimited time — has not been built and cannot be.

### BUT: the counter is exponentially long

```lean
theorem card_memory (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n
```

`n` bits of memory means `2 ^ n` states. A laptop with 16 GB of memory has about `2` to the
power 137 billion states. "Run it that long and look" is decidable in principle and has no
meaning in practice. For real machines, undecidability turns up wearing the costume of
infeasibility, and the unbounded tape machine is simply the honest way to say so.

### What a machine beyond the tape machine would need

Each known design drops one of Turing's three assumptions, and each runs into a named wall.

| Design | What it needs | The wall |
|---|---|---|
| Do infinitely many steps in a finite time (ever-faster clock; computer sent along a special path near a black hole) | unbounded speed, or a spacetime where one observer sees another's entire infinite future | unbounded energy; a signal that arrives infinitely blue-shifted; a computer that never fails over infinite time |
| Compute with infinitely precise real numbers (analog machines, neural nets with real weights) | one physical quantity that stores infinitely many digits, set and read exactly | a finite region with finite energy holds finitely much information (Bekenstein bound); thermal and quantum noise |
| Plug in an oracle (a natural process whose results no program can produce) | such a process, reproducible, with a readable output | the only known candidate is randomness, which provably does not help; and an oracle cannot be audited |

Two of those "walls" are theorems in this repository.

* **Randomness does not help.** A quantum random bit source plausibly does output a sequence
  no program can produce. A decider that uses random bits is still no better than a coin on
  some program (`randomized_no_better_than_coin`). The general theorem is de Leeuw, Moore,
  Shannon and Shapiro (1956): whatever a machine with a coin computes with positive
  probability, a machine without one computes.
* **You could not check the box.** Suppose someone sells you a halting oracle. When it says
  "halts" you can verify by running the program (`halting_semidecidable`). When it says "loops
  forever" there is no mechanical way to catch it lying (`looping_not_semidecidable`). You
  would be buying half an oracle and taking the other half on faith.

The nearest thing to a natural oracle in known physics: the wave equation, started from a
computable but rough initial shape, can evolve to a value no program computes (Pour-El and
Richards 1981), and the spectral gap of a quantum material is undecidable in general (Cubitt,
Perez-Garcia and Wolf 2015). Neither gives a readout, because finite-precision measurement
washes the effect out.

### So what actually makes a computer better?

In decreasing order of how buildable it is:

1. **More memory and time.** Strictly more power, provably. This is the ladder above.
2. **Quantum hardware.** The same computable functions, believed to be exponentially faster on
   some problems, such as factoring. A change in cost, not in what is computable.
3. **A smaller language.** Give up some programs and every remaining question becomes
   decidable (`loopFree_halts`). A proof checker beside the machine is the same move. This
   repository is an instance: Lean accepts only programs it can prove terminate.
4. **Trial-and-error use.** Accept answers that are right in the limit and carry no
   certificate (`halting_limitComputable`). Learning systems, solvers with timeouts and the
   busy beaver deciders all work this way.
5. **Stronger axioms.** More busy beaver values become provable. Choosing the axioms is the
   non-mechanical step, and their soundness is the bet.

The first step toward a true hypercomputer would not be an architecture. It would be an
experiment: a physical quantity that theory says is non-computable *and* that can be measured
to unlimited precision. None is known.

## What is and is not formalised

* **Proved here:** `unprovable_of_implies_con` (axiom-free); `busyBeaver_proved_finitely_often`;
  the finite-machine theorems and the two worked machines.
* **Cited:** the 745-state machine and that ZFC proves the implication in step 3; the space
  hierarchy theorem; the physical bounds; de Leeuw et al.; Pour-El and Richards.
* **Not claimed:** that hypercomputation is physically impossible. The text lists the known
  obstacles. It is not a proof that no way around them exists.

## Sources

* A. Yedidia, S. Aaronson, *A relatively small Turing machine whose behavior is independent of
  set theory* (2016), [arXiv:1605.04343](https://arxiv.org/abs/1605.04343); S. O'Rear (2016–17);
  J. Riebel (2023).
* K. de Leeuw, E. F. Moore, C. E. Shannon, N. Shapiro, *Computability by probabilistic
  machines* (1956).
* R. E. Stearns, J. Hartmanis, P. M. Lewis, *Hierarchies of memory limited computations* (1965).
* M. B. Pour-El, I. Richards, *The wave equation with computable initial data such that its
  unique solution is not computable*, Advances in Mathematics 39 (1981).
* T. Cubitt, D. Perez-Garcia, M. Wolf, *Undecidability of the spectral gap*, Nature 528 (2015).
* M. Hogarth (1992); G. Etesi, I. Németi (2002) — relativistic computation.
* H. Siegelmann, *Computation beyond the Turing limit*, Science 268 (1995).
* J. Bekenstein, *Universal upper bound on the entropy-to-energy ratio for bounded systems* (1981).
