# Yes, and …, but …

**Gödel and Turing, machine-checked in Lean 4 — and then stress-tested from the side.**

This repository does two things.

1. It **proves what they proved**: the halting problem is undecidable (Turing 1936); every
   effective, consistent, sufficiently expressive formal system is incomplete (Gödel 1931, in
   Rosser's 1936 form) and cannot prove its own consistency (Gödel's second theorem, via Löb).
2. It then **looks for holes** by changing the rules — three outputs instead of two, four
   outputs, force-stopping the troublemakers, flipping coins, thresholding confidence scores,
   merging "zero" with "not" — and proves what happens in each case.

Every result is stated in the form **yes, and …, but …**:

* **YES** — the classical theorem is right, and here is the proof.
* **AND** — the alternative view is also right about something real, and here is *that* proof.
* **BUT** — here is the price the alternative pays, also proved.

**196 theorems, 0 `sorry`.** `lake build` checks everything; `lake env lean Audit.lean` prints
the axioms each of the 144 headline theorems depends on (only Lean's standard three — and Lawvere, Cantor,
Löb and Gödel II use none at all).

## The one-paragraph answer

A decider with a third output — halt / loop / **STOP** — is *not* refuted by Turing's
argument, and such deciders exist. But the third output cannot be reserved for "pathological"
programs: every sound decider must say STOP on some program that halts *and* on some program
that loops; the set of programs that fool a given decider is itself undecidable; and four
outputs, or forty, change nothing. The number of outputs was never the problem — being
required to *commit on every input* was. A third output buys soundness at the price of
completeness. That is exactly Gödel's trade (consistent ⇒ incomplete), and both follow from one
fact: **negation has no fixed point in a two-valued world.** Add a third value and negation
gets a fixed point — the value "I don't know", or the program that never returns — and the
paradox dissolves into a gap.

## The ledger

### Turing

| Question | YES | AND | BUT |
|---|---|---|---|
| **Is there a yes/no halting decider?** | No. For every computable `H` there is an explicit *inverter* program that `H` misjudges. `halting_undecidable` · `turing_diagonal` · `every_clone_fools` | It is not an artefact of numbering or of the machine model. `exists_program_with_undecidable_halting_set` · `no_inverter` | It is a statement about *all* programs with *certainty*. Any finite set is decidable. `finite_set_decidable` |
| **Semi-decidable?** | Halting is: run it and wait. `halting_semidecidable` | Guesses even converge to the truth for *every* program, changing their mind at most once. `guess_converges` | Looping is not semi-decidable, and no computable bound says how long to wait. `looping_not_semidecidable` · `no_computable_runtime_bound` |
| **Three outputs: halt / loop / STOP?** | Sound three-valued deciders exist. The diagonal argument has no force against them. `fuel_sound` · `Three.neg_fixed_iff` | There is an endless ladder of better ones; every halting program is eventually recognised. `no_best_decider` · `fuel_complete_in_limit` | STOP must be issued to a halting program *and* to a looping one. `must_stop_a_halter` · `must_stop_a_looper` |
| **Four outputs? More?** | With four values negation has two fixed points (gap and glut). `Four.neg_fixed_iff` | — | The non-committal verdicts, however many, still cover a halter and a looper. `four_valued` · `many_valued_must_stop` |
| **Force-stop exactly the programs that invert `H`?** | If the kill-list covers every program `H` gets wrong, the result never lies. `forceStop_sound` | — | That set is undecidable, so any computable kill-list also kills an innocent program. `wrong_set_undecidable` · `must_stop_innocent` · `clones_undecidable` |
| **Stop everything from outside (watchdog, total languages)?** | Every supervised run ends; languages where everything halts exist and are checkable. `supervised_computable` · `loopFree_total` · `loopFree_primrec` | — | Every watchdog kills some harmless total function in *all* its implementations; every total language misses one. `watchdog_kills_every_implementation` · `total_language_misses_a_function` |
| **Flip coins?** | — | — | Some program is judged correctly on at most half the coin flips. `randomized_no_better_than_coin` |
| **Calibrated confidence + threshold?** | Graded negation has a fixed point, ½: no paradox. `graded_neg_fixed_iff` | — | No threshold separates; the uncertain band holds both kinds; a pathology score is never exact. `score_cannot_separate` · `score_band_contains_both` · `pathology_score_imperfect` |
| **Small error on random programs?** | **Yes.** For *any* distribution on programs and any ε > 0 a computable decider errs with probability < ε. `average_case_decider` | — | Those deciders cannot be produced by one algorithm. `no_uniform_family` |
| **Keep growing: can a system that never stops improving outrun the theorem?** | Growth beats every fixed obstacle, and no single program is undecidable in itself. `stage_obstacle_caught_later` · `no_absolutely_undecided_program` | In the limit every program gets the right answer. `guess_converges` | A growth *rule* is itself one system: some looper is certified at no stage. `growing_deciders_miss_a_looper` |
| **Why not just compute an estimate of halting?** | You can: a computable count that never overshoots, only improves, and reaches the truth. `haltCountBy_computable` · `haltCountBy_converges` | One number answers `n` halting questions — the compression inside Chaitin's Ω. `count_pins_down_halting` | The error bar is not computable: floor and ceiling never meet for all but finitely many `n`. `error_bar_never_closes` · `exact_count_known_finitely_often` |
| **How long is long enough? (busy beaver)** | Knowing the busy beaver decides halting: run that long and look. `busyBeaver_decides` | Values are found by proving non-halting, not by waiting (BB(5), cited). | It outgrows every computable function, infinitely often. `busyBeaver_outgrows` · `busyBeaver_not_computable` |
| **Is there a computer beyond Turing?** | Provably: trial-and-error machines and oracle machines are strictly stronger. `trial_and_error_beyond_turing` · `oracle_machines_beyond_turing` | The halting estimate already is one; it never says when it is done. `haltCount_limitComputable` | The diagonal comes along: the stronger model has its own unsolvable problem, and so does every model. `limitDiagonal_not_limitComputable` · `no_inverter` |
| **How do you build a better computer?** | Every machine ever built has finite memory, and its halting problem is decidable: count to (states + 1). `decideHalts_correct` · `halts_within_card` | More memory is strictly more power; the tape machine is the top of that ladder, not a baseline. | `n` bits is `2 ^ n` states, so the decider is infeasible. Beyond the tape machine every design needs an actual infinity. `card_memory` |

### Gödel

| Question | YES | AND | BUT |
|---|---|---|---|
| **First incompleteness theorem** | Effective + consistent + expressive ⇒ an undecidable sentence. `godel_rosser` · `godel_first_true_but_unprovable` · `provability_undecidable` | Drop any one hypothesis and the rest are satisfiable: `everythingProvable_spec` (inconsistent), `truth_complete` (not effective), `tiny_spec` (not expressive). Real complete theories: `dense_linear_orders_complete` · `algebraically_closed_fields_complete` | Inconsistent = worthless; truth = unusable (`truth_not_effective`); weak = cannot count (`tiny_not_expressive`). |
| **Second incompleteness theorem** | A consistent system satisfying the derivability conditions cannot prove its own consistency. `lob` · `godel_second` | The proof needs only minimal implicational logic. Intuitionism is no escape. | Self-reference is load-bearing: "truth" satisfies every other hypothesis and does assert its own consistency. `truthModel_no_diagonal` |
| **"What if zero and not are the same operator?"** | Same *symbol*: nothing breaks. `Formula.print_injective` · `godelNumber_injective` | Same *kind of thing* (type-free universe): every operator has a fixed point, so no contradiction. `Untyped.every_operator_has_fixed_point` | …and therefore such a universe cannot be two-valued. `Untyped.no_bivalence`. Same *function*: logic collapses. `boolean_algebra_collapses` |
| **"Zero as an operator reflects, thus negates"** | True: `-x = 0 - x`, `¬` is `0 ^ ·`, and Lean defines `¬p` as `p → False`. `neg_is_zero_minus` · `zero_pow_is_bool_not` · `lean_not_is_arrow_into_false` | Three-valued logic *is* the signs −, 0, + with negation as reflection; STOP is zero. `Three.toSign_neg` · `Three.toSign_bijective` | Two-valued logic is that world with zero deleted, which is why negation has no fixed point there. `Bool.toSign_ne_zero` · `sign_neg_fixed_point_free_off_zero` |
| **Zeta, −1/2, and the critical line** | `ζ(0) = −1/2`, and 1/2 is the axis of the mirror `s ↦ 1 − s̄`. `zeta_at_zero` · `zeta_mirror_fixed_iff` | Zeros in the strip come in mirrored pairs; RH says they sit on the mirror. `zeta_zero_mirror` · `riemannHypothesis_iff_zeros_on_mirror` | A shared constant is not a shared cause. The real link is that RH is a halting question (cited). |
| **A growing theory: keep adding Gödel sentences?** | Each Gödel sentence is a theorem of the next theory. | — | If the growth is mechanical, one sentence is undecided at *every* stage. `growing_system_still_incomplete` |
| **Chaitin: can a system prove that a number is complex?** | Almost every number is complex, and upper bounds are easy. `finitely_many_simple` · `complexity_le` | — | A sound mechanical system certifies complexity above a fixed threshold for no number at all. `chaitin_incompleteness` · `complexity_not_computable` |
| **Why can't ZFC prove the value of BB(745)?** | The value exists; a 745-state machine halts exactly if ZFC is inconsistent (cited). | Proving the value would prove ZFC's own consistency. `unprovable_of_implies_con` · `godel_second` | No system escapes: a sound mechanical system proves finitely many busy beaver values. `busyBeaver_proved_finitely_often` |
| **What if the rules of logic are wrong?** | The proof of Gödel II uses modus ponens, weakening and contraction, and no excluded middle, choice or explosion. `contraction` · `godel_second` | Drop contraction and it fails: a three-valued system with a self-referential sentence is consistent and proves its own consistency. `godel_second_needs_contraction` | Without contraction a hypothesis cannot be reused; without explosion a system may be complete but contradicts itself. `godel_second_of_contraction` · `glut_spec` |

## Read the explainers

* [`docs/01-the-diagonal.md`](docs/01-the-diagonal.md) — one argument behind everything, and where it stops working
* [`docs/02-turing.md`](docs/02-turing.md) — the halting problem with 2, 3, 4, n outputs, force-stops, dice
* [`docs/03-godel.md`](docs/03-godel.md) — incompleteness, consistency, and the three real holes
* [`docs/04-zero-and-not.md`](docs/04-zero-and-not.md) — "what if zero and not are the same operator?"
* [`docs/05-honest-accounting.md`](docs/05-honest-accounting.md) — what is machine-checked, what is cited, what is speculation
* [`docs/06-growing-systems.md`](docs/06-growing-systems.md) — does a system that keeps growing outrun Gödel?
* [`docs/07-estimates-and-chaitin.md`](docs/07-estimates-and-chaitin.md) — why estimates of halting come without error bars; Chaitin's theorem
* [`docs/08-omega-busy-beavers-and-beyond.md`](docs/08-omega-busy-beavers-and-beyond.md) — why Ω is random, zeta and −1/2, busy beavers, computers beyond Turing
* [`docs/09-zfc-and-better-computers.md`](docs/09-zfc-and-better-computers.md) — why ZFC cannot prove a busy beaver value; what a better computer would take
* [`docs/10-could-we-be-wrong.md`](docs/10-could-we-be-wrong.md) — could we just be wrong? which rules the proofs use, and what happens without them
* [`explainer/index.html`](explainer/index.html) — a one-page visual version with an interactive decider bench (open it in a browser)

## Read the proofs

| File | Contents |
|---|---|
| [`YesAndBut/Diagonal.lean`](YesAndBut/Diagonal.lean) | Lawvere's fixed-point theorem; where negation has a fixed point |
| [`YesAndBut/Turing/Classic.lean`](YesAndBut/Turing/Classic.lean) | Halting is undecidable, three ways; Rice; the wrong-set |
| [`YesAndBut/Turing/ManyValued.lean`](YesAndBut/Turing/ManyValued.lean) | halt / loop / STOP; four values; force-stop |
| [`YesAndBut/Turing/Total.lean`](YesAndBut/Turing/Total.lean) | Total languages and watchdogs |
| [`YesAndBut/Turing/Probabilistic.lean`](YesAndBut/Turing/Probabilistic.lean) | Coins, scores, average case |
| [`YesAndBut/Godel/Incompleteness.lean`](YesAndBut/Godel/Incompleteness.lean) | Gödel–Rosser, and the three holes |
| [`YesAndBut/Godel/Second.lean`](YesAndBut/Godel/Second.lean) | Löb's theorem and Gödel II |
| [`YesAndBut/Godel/ZeroAndNot.lean`](YesAndBut/Godel/ZeroAndNot.lean) | Shared symbols, type-free universes, zero as the mirror of negation |
| [`YesAndBut/Godel/Escapes.lean`](YesAndBut/Godel/Escapes.lean) | Complete theories that really exist |
| [`YesAndBut/Growing.lean`](YesAndBut/Growing.lean) | Growing deciders and growing theories |
| [`YesAndBut/Turing/Estimates.lean`](YesAndBut/Turing/Estimates.lean) | Estimates of halting, error bars, Chaitin's incompleteness theorem |
| [`YesAndBut/Turing/Beyond.lean`](YesAndBut/Turing/Beyond.lean) | Busy beavers; trial-and-error and oracle machines; their diagonal |
| [`YesAndBut/Zeta.lean`](YesAndBut/Zeta.lean) | `ζ(0) = −1/2`, the critical line as a mirror axis |
| [`YesAndBut/Turing/Finite.lean`](YesAndBut/Turing/Finite.lean) | Finite machines: halting is decidable, at exponential cost |
| [`YesAndBut/Godel/Rules.lean`](YesAndBut/Godel/Rules.lean) | Which rules Gödel II needs; logic without contraction; inconsistency without explosion |
| [`Audit.lean`](Audit.lean) | Axiom audit of every headline theorem |
| [`experiments/ZeroIsNot.lean`](experiments/ZeroIsNot.lean) | What Lean does if you declare `Not` to be the zero operator (not part of the library: it adds an inconsistent axiom on purpose) |

## Check it yourself

```bash
# install Lean's version manager, if you have not: https://lean-lang.org/install/
lake exe cache get        # download prebuilt Mathlib (a few minutes)
lake build                # type-check every proof in this repository
lake env lean Audit.lean  # print the axioms behind each headline theorem
```

Built against Lean `v4.37.0` and Mathlib `v4.37.0`. The model of computation is Mathlib's
`Nat.Partrec.Code` (partial recursive functions, equivalent to Turing machines).

## What is *not* claimed

* Gödel's arithmetisation — that Peano Arithmetic in particular satisfies the "expressive"
  hypothesis and the derivability conditions — is **assumed, not proved** here. The theorems
  are about any system that has those properties.
* Statements about physics or "the universe" in the explainers are clearly marked as
  speculation or as citations of published results. Nothing here proves anything about nature.

See [`docs/05-honest-accounting.md`](docs/05-honest-accounting.md).
