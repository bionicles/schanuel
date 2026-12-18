# 10. Could we just be wrong? What if the rules are wrong?

*Lean file: [`YesAndBut/Godel/Rules.lean`](../YesAndBut/Godel/Rules.lean)*

Three different worries hide in that question. They have three different answers.

| Worry | Answer |
|---|---|
| A step in the proof is wrong | Almost certainly not. What could be wrong is what a statement *means*. |
| The rules of logic are wrong | The proof uses very few. Remove the right one and the theorem really does fail. |
| Arithmetic itself is inconsistent | Cannot be excluded from inside. Most of these theorems would survive anyway. |

---

## 1. "We missed a step"

The incompleteness theorems are among the most heavily checked results in mathematics. They
have been verified by machine in several unrelated proof assistants: Shankar in the
Boyer–Moore prover (1986), O'Connor in Coq (2005), Harrison in HOL Light, Paulson in Isabelle
(both theorems, 2013–15), and in Lean. Different people, different logics, different checking
programs. A shared slip in the argument is not a live possibility.

A machine check has one blind spot. It confirms that a statement follows from the definitions.
It does not confirm that the statement says what the English next to it says. If this
repository is wrong somewhere, that is where:

* `Halts` here means "this partial recursive function is defined at 0". That this captures
  every mechanical procedure is the Church–Turing thesis, an assumption.
* That real Peano Arithmetic is "expressive", and satisfies the derivability conditions, is
  a hypothesis in each theorem. It is cited, not proved here.
* The busy beaver and complexity here count by program index, not by states or bits.

The guards: `lake build` with no `sorry`, an axiom audit of 144 theorems, and a script that
checks every theorem named in these pages exists. None of that checks my English.

## 2. "The rules are wrong"

Then ask which rules were used. Gödel's second theorem, as proved here, needs:

1. modus ponens;
2. weakening — a hypothesis may go unused;
3. **contraction** — a hypothesis may be used twice;
4. three facts about the provability predicate;
5. one self-referential sentence.

It does **not** need the law of excluded middle, the axiom of choice, or "from a contradiction,
anything follows". Lean confirms that the proof depends on no axioms at all. So constructive
mathematics does not escape, and neither does any logic that merely gives up classical
reasoning.

Now remove the ingredients one at a time.

### Remove self-reference: the theorem fails

Read "provable" as "true". All the other rules hold, the system is consistent, and it asserts
its own consistency. What is missing is the self-referential sentence
(`truthModel_no_diagonal`, in [the Gödel explainer](03-godel.md)).

### Remove contraction: the theorem fails, and the third value comes back

```lean
theorem ProvabilityLogic.contraction (A B : F) : T.Pr (T.imp (T.imp A (T.imp A B)) (T.imp A B))

theorem godel_second_needs_contraction :
    ∃ T : ContractionFreeLogic Three,
      T.HasLobSentence T.bot ∧ T.Consistent ∧ T.Pr T.Con ∧ ¬ T.Contraction

theorem ContractionFreeLogic.godel_second_of_contraction (hc : T.Contraction)
    (hdiag : T.HasLobSentence T.bot) (hcons : T.Consistent) : ¬ T.Pr T.Con
```

The first line says the usual axioms contain contraction. The second is the surprise. In
three-valued Łukasiewicz logic, with "provable" read as "has the value yes":

* modus ponens, weakening, chaining and exchange all hold;
* all three provability conditions hold;
* a sentence equivalent to its own negation exists — it has the middle value;
* the system is consistent;
* **the system proves its own consistency.**

The only rule missing is contraction. The third line closes the gap from the other side: put
contraction back, and Gödel's second theorem returns.

So the proof has exactly one step that uses an assumption twice, and everything turns on it.
The step is "the Gödel sentence is provable" used once to conclude something and again to
feed that conclusion back in. Forbid the reuse and the loop does not close.

This is the same exit as before, reached by a different door. The self-referential sentence
does not vanish and does not explode. It takes the value in the middle.

**The price.** Reasoning without contraction is weak. You may not use a lemma twice without
paying for it twice. Ordinary proofs by induction reuse their hypothesis freely, so ordinary
arithmetic does not survive intact. Naive set theory is consistent in such logics (Grishin
1982), and arithmetic with a full truth predicate is consistent in the infinite-valued
Łukasiewicz logic, but it is then forced to disagree with the standard counting numbers
(Hájek, Paris and Shepherdson 2000). And this model's "provable" is really "true": it shows
which rule the argument rests on. It is not an arithmetic that proves itself consistent.

### Remove explosion: it was never used, but the dilemma changes

Gödel's first theorem is usually said as a dilemma: a mechanical, expressive system is
**incomplete or inconsistent**. Everyone takes the first horn, because classically an
inconsistent system proves everything. That is the rule of explosion. Drop it and the second
horn becomes habitable:

```lean
theorem glut_spec :
    glut.Effective ∧ glut.Complete ∧
    (∀ c : Code, c.eval 0 = Part.some 0 → glut.Provable (c, true)) ∧
    (∀ c : Code, c.eval 0 = Part.some 1 → glut.Provable (glut.neg (c, true))) ∧
    ¬ glut.Consistent ∧ ∃ s, ¬ glut.Provable s
```

The glut system has all three properties that no consistent system combines: a machine can
list its theorems, it decides every sentence, and it is expressive. It is inconsistent. It
does not prove everything.

Compare the two repairs:

| | gives up | hard sentences get |
|---|---|---|
| three-valued (STOP) | completeness | **neither** yes nor no |
| glut | consistency | **both** yes and no |

These are the two extra values of four-valued logic, `neither` and `both`
([the diagonal explainer](01-the-diagonal.md)). Some philosophers defend the second reading in
earnest: on Priest's view the Gödel sentence simply is both true and false.

**The price.** Look at what the glut system asserts: "this program outputs 0", of *every*
program. It is complete because it says yes to everything and sometimes also no. A system that
may contradict itself can no longer be trusted when it speaks. Attempts to build a useful
arithmetic this way exist (Meyer's relevant arithmetic, 1976); it turned out not to prove
everything ordinary arithmetic does (Friedman and Meyer 1992).

### Summary of the rule audit

| Drop this | Gödel II | What you get | Cost |
|---|---|---|---|
| excluded middle, choice | still holds | — | nothing gained |
| self-reference | fails | a consistent system asserting its consistency | cannot talk about its own sentences |
| contraction | fails | the same, *with* self-reference; liar at the middle value | cannot reuse a hypothesis |
| explosion | (never used) | complete, mechanical, expressive, non-trivial | contradicts itself |

There is no row that gets everything.

## 3. "Arithmetic is inconsistent and nobody noticed"

This is the worry that cannot be put to rest, and the reason is Gödel's second theorem
itself: a system cannot certify its own consistency, so the certificate always comes from
somewhere stronger, which needs a certificate too.

It has happened. Frege's foundations (broken by Russell, 1902), Church's first logic (Kleene
and Rosser, 1935), the first edition of Quine's *Mathematical Logic* (Rosser, 1942), and
Martin-Löf's first type theory (Girard, 1972) were all inconsistent. Serious mathematicians
have asked the question about arithmetic: Voevodsky lectured on it in 2010, and Nelson
announced a proof that Peano Arithmetic is inconsistent in 2011, withdrawn within days when
Tao and Tausk found the gap.

The evidence the other way:

* Gentzen (1936) proved arithmetic consistent using one principle from outside it, induction
  along a particular ordering. Not a proof from nothing; a proof from something small and
  clear.
* Every historical inconsistency was found quickly, and was repaired by a local change that
  left ordinary mathematics standing.
* Most of mathematics needs far less than set theory. This repository's theorems are checked
  in Lean, whose consistency follows from set theory with some large cardinals (Carneiro
  2019), but the theorems themselves are provable in very weak arithmetic.

### What would survive

Suppose the worst. What becomes of Turing and Gödel?

```lean
theorem turing_diagonal (H : Code → Bool) (hH : Computable H) :
    ∃ d : Code, (H d = true ↔ ¬ Halts d)
```

Turing's theorem is not a belief about infinity. It is a recipe: *give me your decider and I
will hand you the program it gets wrong.* The program is built explicitly, and its failure can
be watched by running it. That does not depend on anyone's axioms being consistent. Gödel's
first theorem is the same kind of thing: given a system, here is its undecided sentence.

And if a system *is* inconsistent, Gödel's theorem does not turn out false. Its hypothesis
fails. An inconsistent system proves everything, so it has no undecided sentences
(`everythingProvable_spec`). That was always one of the two branches.

So the honest position has two parts. We could be wrong that arithmetic is consistent. We are
not wrong that *if* it is consistent, it is incomplete. Those are different claims, and only
the second is a theorem.

## What is and is not formalised

* **Proved here:** that the standard axioms contain contraction; the three-valued model in
  which every rule except contraction holds and the system proves its own consistency; that
  contraction restores the theorem; the glut system.
* **Cited:** the independent formalisations; the results on contraction-free and
  paraconsistent arithmetic; Gentzen's proof; the historical inconsistencies; the consistency
  strength of Lean.
* **Not claimed:** that arithmetic is consistent. Nobody can claim that as a theorem of
  arithmetic.

## Sources

* N. Shankar, *Metamathematics, Machines, and Gödel's Proof* (1986/1994); R. O'Connor (2005);
  J. Harrison (HOL Light); L. Paulson, *A machine-assisted proof of Gödel's incompleteness
  theorems for the theory of hereditarily finite sets* (2014).
* V. N. Grishin, *Predicate and set-theoretic calculi based on logic without contractions* (1982).
* P. Hájek, J. Paris, J. Shepherdson, *The liar paradox and fuzzy logic*, J. Symbolic Logic 65 (2000).
* G. Priest, *In Contradiction* (1987); R. K. Meyer, *Relevant arithmetic* (1976);
  H. Friedman, R. K. Meyer, *Whither relevant arithmetic?* (1992).
* G. Gentzen, *Die Widerspruchsfreiheit der reinen Zahlentheorie* (1936).
* V. Voevodsky, *What if current foundations of mathematics are inconsistent?* (lecture, 2010).
* M. Carneiro, *The type theory of Lean* (2019).
