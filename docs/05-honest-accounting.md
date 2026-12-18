# 5. Honest accounting

A proof assistant only certifies what was actually stated. This page separates what the
repository proves from what it assumes, cites, or merely suggests.

## Machine-checked

Every `theorem` in `YesAndBut/` is checked by Lean 4 against Mathlib. There is no `sorry`, no
custom axiom. `Audit.lean` prints the axioms behind each of the 144 headline theorems:

| Axioms used | Theorems |
|---|---|
| **none** | `lawvere`, `cantor_prop`, `no_inverter`, `prop_not_fixed_point_free`, `fixed_point_free_ne_const`, `lob`, `godel_second`, `godel_sentence_unprovable`, `godel_sentence_unrefutable`, `truthModel_no_diagonal`, `Untyped.every_operator_has_fixed_point`, `Untyped.no_bivalence`, `sign_neg_fixed_iff`, `Three.toSign_neg`, `Three.toSign_bijective`, `Bool.toSign_ne_zero`, `lean_not_is_arrow_into_false`, `not_ne_const_false`, `everything_follows_if_not_is_const_false`, `negation_named_zero_fixed_point_free`, `unprovable_of_implies_con`, `contraction`, `godel_second_needs_contraction`, `godel_second_of_contraction` |
| `propext` only | the three- and four-valued tables, unique readability |
| up to `propext`, `Classical.choice`, `Quot.sound` | everything else, including all computability results |

Those three are Lean's standard axioms. `Classical.choice` enters the computability results
mostly through Mathlib's library, and through statements such as "for every program, either it
halts or it does not".

## Assumed

* **The model of computation.** "Computable" means computable by Mathlib's
  `Nat.Partrec.Code`: the partial recursive functions. That this captures every mechanical
  procedure is the Church–Turing thesis, which is not a mathematical statement and is not
  proved by anyone.
* **Gödel's arithmetisation.** `godel_rosser` applies to any system that is effective,
  consistent and *expressive*; `godel_second` to any system satisfying the derivability
  conditions and the diagonal lemma. That **Peano Arithmetic** (or ZFC, or any named system)
  has these properties is not proved here. It is true, it is the long technical half of
  Gödel's paper, and it has been machine-checked elsewhere (the Lean `Foundation` project).
  Here it is a hypothesis, stated explicitly in each theorem.

## Modelling choices worth knowing about

* `Halts c` means "halts on input `0`". Mathlib proves undecidability for any fixed input;
  nothing depends on the choice.
* A randomized decider is modelled as a function of the program and a seed drawn uniformly from
  a computable finite range. This covers algorithms that use a bounded number of coin flips
  per input.
* Confidence scores are natural numbers (think "parts per million"), to stay inside Mathlib's
  computability framework. Thresholds work the same way for rationals.
* `randomized_no_better_than_coin` is stated for an arbitrary seed range `N c`. It is
  informative when `N c ≥ 1`.

## Cited, not formalised

These are published theorems, used in the explainers to place the formal results in context.

* Presburger arithmetic is complete and decidable (Presburger 1929).
* The theory of real closed fields is complete and decidable (Tarski 1951).
* The real exponential field is o-minimal (Wilkie 1996) and decidable assuming Schanuel's
  conjecture (Macintyre–Wilkie 1996).
* Rogers' theorem that acceptable numberings are computably isomorphic.
* That ZFC proves "if `BB(745) = N` then ZFC is consistent" (the 745-state machine of Yedidia,
  Aaronson, O'Rear and Riebel). Proved here: the consequence, `unprovable_of_implies_con`.
* The physical obstacles to hypercomputation (energy, the Bekenstein bound, noise). These are
  listed as known obstacles. No impossibility theorem about physics is claimed.
* Turing's and Feferman's results on progressions of theories along the ordinals (1939, 1962).
* The busy beaver values and bounds (`BB(5) = 47,176,870`, `BB(6) > 2↑↑↑5`, independence from
  ZFC at 745 states), the equivalence of the Riemann hypothesis with a halting question, and
  Shoenfield's limit lemma. Proved here instead: the busy beaver for Mathlib's enumeration
  outgrows every computable function, and trial-and-error and oracle machines strictly
  extend Turing machines.
* Chaitin's theorem that the digits of Ω are algorithmically random (1975), and the related
  results of Solovay (2000), Calude–Dinneen–Shu (2002) and Kučera–Slaman (2001). What *is*
  proved here is the one-sided approximability of the halting count and Chaitin's
  incompleteness theorem for program-size complexity, with size measured by program index.
* Generic-case and average-case results on halting (Hamkins–Miasnikov 2006;
  Köhler–Schindelhauer–Ziegler 2005).
* Logics without contraction tolerate naive self-reference.
* Non-standard provability predicates (Feferman 1960), self-verifying theories (Willard 2001),
  Gentzen's consistency proof (1936).
* Inconsistency of Church's original system (Kleene–Rosser 1935); Curry's paradox.
* Undecidability of the spectral gap (Cubitt–Perez-Garcia–Wolf 2015).

## Speculation

Anything about what the physical universe "respects". The mathematics says what would have to
be true for the theorems to apply (the ability to count and iterate) and what would not help
(more truth values, more verdicts, merged symbols). It does not say what nature is like.

## What would change the conclusions

For completeness, here are the assumptions that carry real weight. Deny one and something
gives.

| Deny this | What you get |
|---|---|
| deciders must be algorithms | an oracle decides halting — and has its own halting problem (`no_inverter`) |
| the system must be fixed | each obstacle is beaten by a later stage (`stage_obstacle_caught_later`) — but a growth *rule* is again one system (`growing_system_still_incomplete`) |
| a decider must commit on every input | sound three-valued deciders (`fuel_sound`) |
| a decider must always be right | error below any ε on any distribution (`average_case_decider`) |
| a decider must answer once and for all | correct in the limit (`guess_converges`) |
| the theory must be able to count | complete theories (`dense_linear_orders_complete`) |
| the theory's axioms must be recognisable | true arithmetic (`truth_complete`) |
| hypotheses may be used twice (contraction) | self-reference without paradox — cited only |
| there are exactly two truth values | the paradox becomes a gap (`Three.neg_fixed_iff`, `part_not_fixed_iff`) |

Every row is an escape. Every row has a price. None of them is a refutation.
