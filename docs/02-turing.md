# 2. Turing: two outputs, three outputs, four outputs, dice

*Lean files: [`Turing/Classic.lean`](../YesAndBut/Turing/Classic.lean) ·
[`Turing/ManyValued.lean`](../YesAndBut/Turing/ManyValued.lean) ·
[`Turing/Total.lean`](../YesAndBut/Turing/Total.lean) ·
[`Turing/Probabilistic.lean`](../YesAndBut/Turing/Probabilistic.lean)*

**Setting.** Programs are Mathlib's `Nat.Partrec.Code`, a concrete syntax for the partial
recursive functions (as powerful as Turing machines). `c.eval n` runs program `c` on input `n`.
`Halts c` means `c` halts on the blank input `0`.

---

## 2.1 What Turing proved

> **YES.** No computable procedure with a yes/no output decides halting.
> `halting_undecidable`, `no_two_valued_decider`

The proof, with the witness in your hand:

```lean
theorem exists_inverter (H : Code → Bool) (hH : Computable H) :
    ∃ d : Code, ∀ n, d.eval n = bif H d then Part.none else Part.some 0

theorem turing_diagonal (H : Code → Bool) (hH : Computable H) :
    ∃ d : Code, (H d = true ↔ ¬ Halts d)
```

Given any candidate decider `H`, there is a program `d` — the **inverter** — that asks `H`
about its own source code and does the opposite: if `H` says "halts" it loops, if `H` says
"loops" it halts. `H` is wrong about `d`. (That a program can obtain its own source is Kleene's
recursion theorem, `Nat.Partrec.Code.fixed_point₂` in Mathlib.)

> **AND.** It is not a fluke of one unlucky source text. In the 1936 self-application form,
> *every* program that behaves like the diagonal program defeats `H`. `every_clone_fools`

> **AND.** It is not an artefact of how programs are numbered. One single universal program has
> an undecidable set of halting *inputs*; no numbering of programs appears in the statement.
> `exists_program_with_undecidable_halting_set`

> **AND.** It is not an artefact of the machine model. `no_inverter` (see
> [the diagonal](01-the-diagonal.md)) makes no assumption about what a "program" is.

> **BUT.** The theorem is about *every program* and *certainty*. For any finite set of programs
> there is a decider that is right on all of them (`finite_set_decidable`). Undecidability
> never stops you from settling a particular case; it stops one method from settling all cases.

## 2.2 Semi-decidable?

> **YES.** Halting is semi-decidable: run the program and wait. If it halts you find out.
> `halting_semidecidable`

> **AND.** More is true. Let `guess k c` be "did `c` finish within `k` steps?". For **every**
> program — pathological or not — the sequence `guess 0 c, guess 1 c, guess 2 c, …` is
> eventually constant and eventually *correct*, and it changes its mind at most once.
> `guess_converges`, `guess_mono`
>
> Halting is *decidable in the limit* (Gold 1965, Putnam 1965). A decider that may revise
> its answer once gets everything right.

> **BUT.** Looping is **not** semi-decidable (`looping_not_semidecidable`): "yes" has a finite
> witness, the run itself; "no" has none. And you can never know the guesses have settled:
> no computable function bounds the running time of halting programs.
>
> ```lean
> theorem no_computable_runtime_bound (m : Code → ℕ) (hm : Computable m) :
>     ∃ c, Halts c ∧ guess (m c) c = false
> ```
>
> Whatever patience `m c` you compute, some program halts just after it runs out.

## 2.3 Three outputs: halt / loop / STOP

The hunch: *let the decider have a third output, STOP, meaning "no verdict; kill it". Use STOP
on the pathological programs that invert the decider. Decide everything else.*

A verdict is `Option Bool`: `some true` = halts, `some false` = loops, `none` = STOP. A
three-valued decider is **sound** if it is never wrong when it commits:

```lean
def Sound (H : Code → Verdict) : Prop :=
  ∀ c, (H c = Verdict.halts → Halts c) ∧ (H c = Verdict.loops → ¬ Halts c)
```

> **YES.** Sound three-valued deciders exist. The simplest: run for `k` steps; if it finished
> say "halts", otherwise STOP. `fuel_sound`, `fuel_computable`
>
> Turing's argument has no force here. Build the inverter against a three-valued decider and
> the decider answers STOP; the inverter then does whatever it does, and STOP was not a lie.
> In [diagonal](01-the-diagonal.md) terms: three-valued negation has a fixed point
> (`Three.neg_fixed_iff`).

> **AND.** There is an endless ladder. More budget only helps (`fuel_mono`); every halting
> program is recognised from some budget on (`fuel_complete_in_limit`); and *every* sound
> computable decider — not just the timeout ones — can be strictly improved:
>
> ```lean
> theorem no_best_decider (H : Code → Verdict) (hH : Computable H) (hs : Sound H) :
>     ∃ H' : Code → Verdict, Computable H' ∧ Sound H' ∧
>       (∀ c, H c ≠ Verdict.stop → H' c = H c) ∧ ∃ c, H c = Verdict.stop ∧ H' c ≠ Verdict.stop
> ```
>
> There is no top rung. This is the positive content of undecidability: termination analysis
> is a field that can never be finished.

> **BUT.** STOP cannot be reserved for pathological programs.
>
> ```lean
> theorem must_stop_a_halter (H : Code → Verdict) (hH : Computable H) (hs : Sound H) :
>     ∃ c, H c = Verdict.stop ∧ Halts c
>
> theorem must_stop_a_looper (H : Code → Verdict) (hH : Computable H) (hs : Sound H) :
>     ∃ c, H c = Verdict.stop ∧ ¬ Halts c
> ```
>
> **Every** sound decider says STOP on a program that would have halted, and on a program that
> would have looped. The proof is one line of thought: if STOP only ever landed on loopers,
> read STOP as "loops" and you have a perfect yes/no decider — which does not exist. Likewise
> for halters.

## 2.4 Four outputs, or forty

Belnap's four values are pairs *(told "halts"?, told "loops"?)*: halts, loops, **neither**
(unknown), **both** (paradoxical). Negation has *two* fixed points now (`Four.neg_fixed_iff`),
so there are two places to park a diagonal program.

> **BUT.** It changes nothing.
>
> ```lean
> theorem many_valued_must_stop {V : Type*} [Primcodable V] (H : Code → V) (hH : Computable H)
>     (commit : V → Verdict) (hcommit : Computable commit) (hs : Sound fun c => commit (H c)) :
>     (∃ c, commit (H c) = Verdict.stop ∧ Halts c) ∧
>       (∃ c, commit (H c) = Verdict.stop ∧ ¬ Halts c)
> ```
>
> Take any set `V` of verdicts. Say which ones count as a definite "halts" or "loops";
> everything else ("stop", "unknown", "pathological", "both", "ask later" …) is
> non-committal. If the definite verdicts are never wrong, the non-committal ones land on both
> a halting and a looping program. `four_valued` is the Belnap instance.

**The number of outputs was never the problem. Being required to commit on every input was.**

## 2.5 "Force-stop the programs that invert H" — is inversion itself decidable?

This is the sharpest form of the hunch, so here is the sharpest answer. Fix a yes/no decider
`H`. The programs that invert it are the ones it gets wrong:

```lean
def WrongOn (H : Code → Bool) (c : Code) : Prop := ¬ (H c = true ↔ Halts c)
```

> **YES.** *If* you had a kill-list `Q` covering every program `H` gets wrong, then
> "STOP if on the list, otherwise `H`'s answer" never lies. `forceStop_sound`

> **BUT.** No: inversion is itself undecidable.
>
> ```lean
> theorem wrong_set_undecidable (H : Code → Bool) (hH : Computable H) :
>     ¬ ComputablePred (WrongOn H)
> ```
>
> For **any** computable `H`. The reason is almost embarrassing: if you could decide where `H`
> is wrong, you would flip `H`'s answer exactly there and have a perfect decider.

> **BUT.** So the kill-list must over-approximate, and then:
>
> * it kills a program `H` was *right* about — `must_stop_innocent`;
> * it contains a program that would have halted and a program that would have looped —
>   `forceStop_kills_both`.

> **BUT.** Blacklisting the inverter's *behaviour* fails too. No algorithm recognises the
> programs that compute the same function as a given one (`clones_undecidable`), and more
> generally no behavioural property that some program has and some program lacks is decidable
> (`behavioural_property_undecidable` — Rice's theorem). You can ban a source text. You cannot
> ban what it does.

## 2.6 Stop everything from outside: watchdogs and total languages

Give up on being clever and impose order from outside.

**The watchdog.** An external supervisor grants program `c` on input `n` a budget of `t c n`
steps, for any computable policy `t`, and kills it when the budget is spent.

> **YES.** Every supervised run ends. The supervised system as a whole is one total computable
> function; it has no halting problem. `supervised_computable`, `supervised_sound`

> **BUT.**
>
> ```lean
> theorem watchdog_kills_every_implementation (t : Code → ℕ → ℕ) (ht : Computable₂ t) :
>     ∃ g : ℕ → ℕ, Computable g ∧
>       ∀ c : Code, c.eval = (g : ℕ →. ℕ) → ∃ n, supervised t c n = none
> ```
>
> For **every** timeout policy there is a total computable function `g` — it halts on every
> input; nothing pathological — such that *every* correct program for `g` is killed on some
> input. The watchdog removes the halting problem by removing computations that were going to
> finish.

**The fence.** Admit only programs from a language in which nothing can loop.

> **YES.** Such languages exist and are syntactically checkable. Programs without unbounded
> search always halt (`loopFree_total`), and the check is primitive recursive
> (`loopFree_primrec`). Inside the fence the answer to "does it halt?" is always yes.
>
> This is not exotic. Lean itself works this way: its termination checker accepts a definition
> only if it can prove it terminates, and rejects — says STOP to — the rest.

> **BUT.**
>
> ```lean
> theorem total_language_misses_a_function (e : ℕ → Code) (he : Computable e)
>     (htot : ∀ i n, ((e i).eval n).Dom) :
>     ∃ f : ℕ → ℕ, Computable f ∧ ∀ i, (e i).eval ≠ (f : ℕ →. ℕ)
> ```
>
> **Any** effectively listable language of always-halting programs is missing a total
> computable function. You cannot have all three of: every admitted program halts; admission is
> checkable; every always-halting function is admitted. (`loopFree_misses_a_function` is the
> concrete case.)

## 2.7 Dice

"Probabilistic" can mean three different things. They get three different answers.

### The decider flips coins

> **BUT.** No help.
>
> ```lean
> theorem randomized_no_better_than_coin (H : Code → ℕ → Bool) (hH : Computable₂ H)
>     (N : Code → ℕ) (hN : Computable N) :
>     ∃ c, 2 * ((Finset.range (N c)).filter fun r => (H c r = true ↔ Halts c)).card ≤ N c
> ```
>
> Let `H c r` read a random seed `r` drawn uniformly from `N c` possibilities. Then on some
> program it is right for **at most half** the seeds. Proof: otherwise a majority vote over all
> seeds is a deterministic decider. Randomness can be voted away, so it cannot beat Turing.

### The decider outputs a calibrated confidence, and we threshold it

> **YES.** There is no paradox. Graded negation `x ↦ 1 − x` has a fixed point, `1/2`
> (`graded_neg_fixed_iff`). A forecaster asked about its own inverter can coherently say
> "50%".

> **BUT.** A threshold turns a score back into a verdict.
>
> * No threshold on a computable score decides halting. `score_cannot_separate`
> * With two thresholds — trust "halts" above `hi`, trust "loops" below `lo` — if the confident
>   calls are never wrong, the band in between contains **both** a halting and a looping
>   program. `score_band_contains_both`
> * A "probability that this program is one that fools `H`" score, with any kill threshold,
>   either lets a fooling program through or flags an innocent one.
>   `pathology_score_imperfect`
>
> Stopping the programs "with significant probability of being pathological" is a three-valued
> decider with the abstain region drawn by a number. §2.3 applies unchanged.

### The *programs* are random

> **YES, AND.** Here probability genuinely wins.
>
> ```lean
> theorem average_case_decider (μ : PMF Code) (ε : ℝ≥0∞) (hε : 0 < ε) :
>     ∃ D : Code → Bool, Computable D ∧
>       μ.toOuterMeasure {c | ¬ (D c = true ↔ Halts c)} < ε
> ```
>
> For **every** probability distribution on programs and **every** ε > 0 there is a computable
> yes/no decider whose probability of error is below ε. Undecidability is a worst-case
> phenomenon; it says nothing against being right 99.9999% of the time.

> **BUT.** The proof hard-codes the answers for the finitely many programs carrying most of the
> probability. Those tables *exist*; nobody can compute them:
>
> ```lean
> theorem no_uniform_family (D : ℕ → Code → Bool) (hD : Computable₂ D) (r : Code → ℕ)
>     (hr : Computable r) : ¬ ∀ k c, r c ≤ k → (D k c = true ↔ Halts c)
> ```
>
> No single algorithm produces a decider that is right on all programs up to size `k`, for
> each `k`. You can be arbitrarily close to always right. You cannot compute your way there.

*Related published results, not formalised here.* Hamkins and Miasnikov (2006) show that for
one standard Turing-machine model, a simple algorithm decides halting on a set of machines of
asymptotic density one. Köhler, Schindelhauer and Ziegler (2005) show that for natural
"optimal" programming systems the error rate of any algorithm stays bounded away from zero
infinitely often. Whether "most programs" are easy depends on how you count programs.

## 2.8 Scorecard for the hunch

| Claim | Verdict |
|---|---|
| "Turing was right about strict yes/no." | **Yes.** |
| "A third output, STOP, escapes the contradiction." | **Yes** — the contradiction, not the difficulty. |
| "…so we can limit ourselves to the non-pathological cases." | **No.** STOP necessarily lands on ordinary halting and ordinary looping programs. |
| "Maybe four outputs?" | **No difference**, for any number of outputs. |
| "Is inversion of `H` itself undecidable?" | **Yes**, for every computable `H`. |
| "Semi-decidable?" | Halting: **yes**. Looping: **no**. In the limit: **everything**. |
| "Stop programs with significant *probability* of being pathological?" | Same as three-valued: the band contains both kinds. |
| "Probabilistic version?" | Coin-flipping decider: **no gain**. Random programs: **arbitrarily small error, for real** — but not uniformly computable. |

## Sources

* A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem* (1936).
* H. G. Rice, *Classes of recursively enumerable sets and their decision problems* (1953).
* E. M. Gold, *Limiting recursion* (1965); H. Putnam, *Trial and error predicates and the
  solution to a problem of Mostowski* (1965).
* J. D. Hamkins, A. Miasnikov, *The halting problem is decidable on a set of asymptotic
  probability one* (2006).
* S. Köhler, C. Schindelhauer, M. Ziegler, *On approximating real-world halting problems* (2005).
* M. Carneiro, *Formalizing computability theory via partial recursive functions* (2019) — the
  Mathlib development these proofs build on.
