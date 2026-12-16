# 7. Why can't we just compute estimates of halting? Is this Chaitin?

*Lean file: [`YesAndBut/Turing/Estimates.lean`](../YesAndBut/Turing/Estimates.lean)*

**The idea.** Fine, nobody can decide halting exactly. But engineers live on estimates. Why
not compute an *estimate* of halting — a number that gets close — and stop worrying?

Short answer: **you can compute the estimate. What you cannot compute is its error bar.** And
yes, that sentence is Chaitin's Ω in one line.

---

## YES: the estimate exists, and it only gets better

Take the first `n` programs. Run them all for `k` steps and count how many have halted.

```lean
def haltCountBy (k n : ℕ) : ℕ        -- halted within k steps, among the first n programs
noncomputable def haltCount (n : ℕ) : ℕ   -- the truth: how many of them halt at all

theorem haltCountBy_computable   : Computable₂ haltCountBy
theorem haltCountBy_le_haltCount (k n : ℕ) : haltCountBy k n ≤ haltCount n
theorem haltCountBy_mono {k k' : ℕ} (h : k ≤ k') (n : ℕ) : haltCountBy k n ≤ haltCountBy k' n
theorem haltCountBy_converges (n : ℕ) : ∃ k₀, ∀ k ≥ k₀, haltCountBy k n = haltCount n
```

Four good properties. The estimate is computable. It never overshoots. More steps never make
it worse. And for every `n` it eventually *equals* the truth, not just approaches it.

Divide by `n` and you have a guaranteed floor on the fraction of programs that halt. This is a
real, usable estimate. (For estimates about one program at a time, see
`average_case_decider` and `score_band_contains_both` in [the Turing explainer](02-turing.md).)

## AND: one number answers `n` questions

```lean
theorem count_pins_down_halting {k n : ℕ} (h : haltCountBy k n = haltCount n) {i : ℕ}
    (hi : i < n) : Halts (ofNat Code i) ↔ guess k (ofNat Code i) = true
```

Suppose someone hands you the true count for the first `n` programs. Run all `n` programs side
by side until that many have halted. Now you know the rest never will. **A single number, about
`log n` bits long, settles `n` separate halting questions.**

That compression is the engine inside Chaitin's Ω. Ω is the probability that a randomly chosen
program halts, and its first `n` binary digits settle halting for every program up to `n` bits
long, by the same run-until-the-total-is-reached argument.

## BUT: nobody can compute the error bar

```lean
theorem haltCount_not_computable : ¬ Computable haltCount

theorem estimate_always_lags (m : ℕ → ℕ) (hm : Computable m) :
    ∃ n, haltCountBy (m n) n < haltCount n
```

The estimates converge to a number that no program outputs. And for *every* computable rule
about how long to wait, there is an `n` where waiting that long was not enough.

The sharpest form: put a floor and a ceiling side by side.

```lean
theorem error_bar_never_closes (U : ℕ → ℕ → ℕ) (hU : Computable₂ U)
    (safe : ∀ k n, haltCount n ≤ U k n) :
    ∃ N, ∀ n ≥ N, ∀ k k', haltCountBy k n < U k' n
```

Let `U` be any computable upper estimate that is never too low. Then for all but finitely many
`n`, the floor stays strictly below the ceiling **at every stage, forever**. The gap can
shrink. It never reaches zero. So the honest report is always "at least this many", never
"this many, give or take".

Why so strong? Because counts are cumulative. An exact count at `n` settles every program
below `n`. If the gap closed at infinitely many `n` you could decide halting. Hence:

```lean
theorem exact_count_known_finitely_often (f : ℕ →. ℕ) (hf : Partrec f)
    (sound : ∀ n v, v ∈ f n → v = haltCount n) : {n | (f n).Dom}.Finite
```

Any program that reports the exact count and is never wrong reports it for **finitely many
`n`** and is silent on the rest. This is the three-valued decider again: to never lie, it must
say STOP almost everywhere. A sound proof system is a special case (search its theorems for
"exactly `v` of the first `n` halt"), so a proof system pins down finitely many counts too.

## Is this Chaitin?

Yes. Line the two up:

| Here (proved) | Chaitin's Ω |
|---|---|
| `haltCountBy k n` is computable and rises to the truth | Ω is the limit of a computable increasing sequence of fractions |
| `haltCount` is not computable | Ω is not computable |
| no computable waiting time suffices (`estimate_always_lags`) | the approximations converge more slowly than any computable function |
| the true count for `n` programs settles all `n` (`count_pins_down_halting`) | the first `n` digits of Ω settle all programs up to `n` bits |
| a never-wrong counter answers finitely often (`exact_count_known_finitely_often`) | a formal system determines only finitely many digits of Ω |

Chaitin adds one thing that is **not** proved here: the digits of Ω are *algorithmically
random*. No program much shorter than `n` bits can output the first `n` digits. The halting
count is the opposite of random — it is highly compressible, which is the whole point of the
previous section. Ω is what you get when you squeeze that information until nothing more comes
out.

## Chaitin's incompleteness theorem (proved)

The companion result *is* formalised here, because it needs nothing but the recursion theorem.

The **complexity** of a number is the size of the smallest program that outputs it.

```lean
noncomputable def complexity (x : ℕ) : ℕ    -- index of the first program that outputs x

theorem complexity_le {c : Code} {x : ℕ} (h : x ∈ c.eval 0) : complexity x ≤ encode c
theorem finitely_many_simple (L : ℕ) : {x | complexity x ≤ L}.Finite
theorem exists_complex (L : ℕ) : ∃ x, L < complexity x
```

Upper bounds are easy: any program that outputs `x` is a certificate. And almost every number
is complex: only finitely many have complexity below any given `L`. So "this number is
complex" is true of nearly everything. Now try to *prove* it of anything:

```lean
theorem chaitin_incompleteness (P : ℕ × ℕ → Prop) (hP : REPred P)
    (sound : ∀ x L, P (x, L) → L < complexity x) :
    ∃ L₀, ∀ x L, L₀ ≤ L → ¬ P (x, L)

theorem complexity_not_computable : ¬ Computable complexity
```

Read `P (x, L)` as "the system certifies that the complexity of `x` exceeds `L`". If the
certificates can be listed by a machine and are never wrong, there is a threshold `L₀` above
which the system certifies **nothing at all** — even though all but finitely many numbers
qualify.

The proof is Berry's paradox ("the smallest number not nameable in under eleven words") turned
into a program. Let a program look up its own index `e`, search the certificates for any pair
`(x, L)` with `L ≥ e`, and print `x`. If the search ever succeeded, a program of index `e`
would be printing a number certified to need an index above `e`.

## The mirror

| | estimate from below | estimate from above | exact value |
|---|---|---|---|
| **how many programs halt** | computable, converges | never closes | not computable |
| **complexity of a number** | blocked above `L₀` | computable (exhibit a program) | not computable |

Halting is confirmed by a finite run, so the count can only be approached from below.
Simplicity is confirmed by a short program, so complexity can only be approached from above.
In both cases one side is free and the other side is where the incompleteness lives.

## So what do estimates buy you?

A lot, as long as the claim is the right shape.

* "At least 71% of these programs halt" — computable, and true forever once computed.
* "This program has not halted in 10⁹ steps" — computable.
* "Our estimate is within 1% of the truth" — **this** is the sentence that cannot be computed
  in general. It can only be earned on restricted classes of programs
  ([total languages](02-turing.md), `loopFree_halts`), or assumed.

A calibrated forecaster is in the same position. It can be right on average
(`average_case_decider`). It cannot compute how far it is from right on the hard cases, because
that number is an error bar on halting.

## What is and is not formalised

* **Size is index, not length.** `complexity x` is the position of the first program that
  outputs `x` in the enumeration of all programs. Kolmogorov and Chaitin use length in bits.
  The index is about `2^length`, and the theorems have the same form.
* **The halting count is a stand-in for Ω.** It has the same one-sided approximability and
  carries the same information. It is not a real number, it is not defined over prefix-free
  programs, and it is not random.
* **Cited, not proved:** that the digits of Ω are algorithmically random (Chaitin 1975); that a
  formal system of complexity `N` determines at most `N + c` digits of Ω (Chaitin); that for a
  suitably chosen universal machine, ZFC cannot determine even one digit (Solovay 2000); that
  for one particular machine exactly 64 digits have been computed (Calude, Dinneen and Shu
  2002); that the random reals approximable from below are exactly the Ω numbers (Calude,
  Hertling, Khoussainov and Wang 1998; Kučera and Slaman 2001).

## Sources

* G. J. Chaitin, *Information-theoretic limitations of formal systems*, J. ACM 21 (1974).
* G. J. Chaitin, *A theory of program size formally identical to information theory*,
  J. ACM 22 (1975).
* R. Solovay, *A version of Ω for which ZFC cannot predict a single bit* (2000).
* C. S. Calude, M. J. Dinneen, C.-K. Shu, *Computing a glimpse of randomness*,
  Experimental Mathematics 11 (2002).
* A. Kučera, T. Slaman, *Randomness and recursive enumerability*, SIAM J. Comput. 31 (2001).
