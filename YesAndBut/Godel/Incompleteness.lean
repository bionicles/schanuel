/-
# Gödel: what he proved (the first incompleteness theorem)

A **formal system** here is deliberately minimal: a set of sentences, a predicate "provable",
and a negation. Nothing about syntax, axioms, or arithmetic is assumed in advance; each theorem
states exactly which extra hypotheses it uses. There are four:

* **effective**   — there is a procedure that lists all theorems (proofs can be checked by
                    machine), and forming a negation is computable;
* **consistent**  — no sentence is provable together with its negation;
* **expressive**  — the system can talk about what programs do, and proves the simple true
                    facts of that kind ("this program outputs 0");
* **complete**    — every sentence is provable or refutable.

**YES (Gödel 1931, Rosser 1936).** The four are incompatible: an effective, consistent,
expressive system has a sentence it can neither prove nor refute (`godel_rosser`). In a system
that proves only truths, there is moreover a *true* sentence of the form "program `c` never
halts" that it cannot prove (`godel_first_true_but_unprovable`).

The proof given here is the one Kleene and Turing made standard: incompleteness is the halting
problem seen from inside logic. If a system decided every sentence, searching through its
proofs would be an algorithm for something no algorithm can do.

**AND.** Drop any one of the four hypotheses and the other three *are* jointly satisfiable —
each with an explicit example below (`everythingProvable`, `truth`, `tiny`). These are the
genuine "holes", and each one costs something.

**What is not formalised here.** That a *particular* system such as Peano Arithmetic is
"expressive" in the above sense is Gödel's arithmetisation of syntax — the long, technical
half of his paper. Here it is a hypothesis. (It has been machine-checked elsewhere, e.g. in the
Lean `Foundation` project.)
-/
module

public import YesAndBut.Turing.Classic

@[expose] public section

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Denumerable

namespace YesAndBut

/-- A formal system, stripped to the bone: sentences `S`, which of them are provable, and how
to negate one. -/
structure FormalSystem (S : Type) where
  /-- `Provable s`: the system proves `s`. -/
  Provable : S → Prop
  /-- The negation of a sentence. -/
  neg : S → S

namespace FormalSystem

variable {S : Type} [Primcodable S] (T : FormalSystem S)

/-- **Effective**: the theorems can be listed by a machine (they form a recursively enumerable
set), and negation is a computable operation on sentences. -/
def Effective : Prop := REPred T.Provable ∧ Computable T.neg

omit [Primcodable S] in
/-- **Consistent**: nothing is both provable and refutable. -/
def Consistent : Prop := ∀ s, ¬ (T.Provable s ∧ T.Provable (T.neg s))

omit [Primcodable S] in
/-- **Complete**: everything is provable or refutable. -/
def Complete : Prop := ∀ s, T.Provable s ∨ T.Provable (T.neg s)

omit [Primcodable S] in
/-- A sentence is **independent** (formally undecidable) if it is neither provable nor
refutable. -/
def Independent (s : S) : Prop := ¬ T.Provable s ∧ ¬ T.Provable (T.neg s)

/-! ## A classical lemma: complete + consistent + effective ⇒ decidable -/

/-- **An effective, consistent, complete system is decidable.** To decide `s`, list all theorems
until `s` or its negation shows up; completeness says one of them will, consistency says only
one. So "complete" is a very strong demand: it would turn proof search into an oracle. -/
theorem decidable_of_complete (hE : T.Effective) (hcons : T.Consistent) (hcomp : T.Complete) :
    ComputablePred T.Provable := by
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨hE.1, ?_⟩
  have h : REPred fun s => T.Provable (T.neg s) := hE.1.comp hE.2
  refine h.of_eq fun s => ⟨fun hn hp => hcons s ⟨hp, hn⟩, fun hnp => ?_⟩
  rcases hcomp s with hp | hn
  · exact absurd hp hnp
  · exact hn

/-! ## YES: Gödel's first incompleteness theorem -/

/-- **Gödel I, semantic form (via Turing).** Suppose an effective system can state
"program `c` never halts" (by a computable translation `neverHalts`), and suppose it is *sound*
about such statements: it proves them only when they are true. Then there is a program that
really never halts, for which the system cannot prove it.

A true, unprovable sentence — and a concrete kind of sentence at that. -/
theorem godel_first_true_but_unprovable (hE : T.Effective) (neverHalts : Code → S)
    (hn : Computable neverHalts) (hsound : ∀ c, T.Provable (neverHalts c) → ¬ Halts c) :
    ∃ c, ¬ Halts c ∧ ¬ T.Provable (neverHalts c) := by
  by_contra hcon
  have h : REPred fun c => T.Provable (neverHalts c) := hE.1.comp hn
  refine looping_not_semidecidable (h.of_eq fun c => ⟨hsound c, fun hl => ?_⟩)
  by_contra hp
  exact hcon ⟨c, hl, hp⟩

/-- **Two sets no algorithm can separate.** No computable yes/no test says `true` on every
program that outputs `0` and `false` on every program that outputs `1`. (It may say anything on
the others — that freedom does not help.) -/
theorem _root_.YesAndBut.recursively_inseparable (f : Code → Bool) (hf : Computable f) :
    ¬ ((∀ c : Code, c.eval 0 = Part.some 0 → f c = true) ∧
       (∀ c : Code, c.eval 0 = Part.some 1 → f c = false)) := by
  rintro ⟨h0, h1⟩
  -- the program that asks `f` about itself and outputs the opposite
  have hg : Partrec₂ fun (c : Code) (_ : ℕ) =>
      bif f c then (Part.some 1 : Part ℕ) else Part.some 0 :=
    (Partrec.cond (hf.comp Computable.fst) (Partrec.const' (Part.some 1))
      (Partrec.const' (Part.some 0))).to₂
  obtain ⟨d, hd⟩ := fixed_point₂ hg
  have hd0 := congrFun hd 0
  cases hfd : f d
  · rw [hfd] at hd0
    have := h0 d hd0
    simp [hfd] at this
  · rw [hfd] at hd0
    have := h1 d hd0
    simp [hfd] at this

/-- **Gödel's first incompleteness theorem, in Rosser's strong form.** Let `T` be

* effective, and
* consistent — *mere* consistency, no assumption that `T` proves only truths — and
* expressive: there is a computable way to write, for each program `c`, a sentence `φ c`
  ("`c` outputs 0") such that `T` proves `φ c` whenever `c` does output `0`, and refutes it
  whenever `c` outputs `1`.

Then some sentence `φ c` is neither provable nor refutable in `T`. -/
theorem godel_rosser (hE : T.Effective) (hcons : T.Consistent) (φ : Code → S)
    (hφ : Computable φ)
    (h0 : ∀ c : Code, c.eval 0 = Part.some 0 → T.Provable (φ c))
    (h1 : ∀ c : Code, c.eval 0 = Part.some 1 → T.Provable (T.neg (φ c))) :
    ∃ c, T.Independent (φ c) := by
  by_contra hcon
  -- every `φ c` is decided, so provability of `φ c` is both r.e. and co-r.e., hence computable
  have hdec : ∀ c, T.Provable (φ c) ∨ T.Provable (T.neg (φ c)) := by
    intro c
    by_contra hc
    push Not at hc
    exact hcon ⟨c, hc.1, hc.2⟩
  have hre : REPred fun c => T.Provable (φ c) := hE.1.comp hφ
  have hre' : REPred fun c => T.Provable (T.neg (φ c)) := hE.1.comp (hE.2.comp hφ)
  have hco : REPred fun c => ¬ T.Provable (φ c) :=
    hre'.of_eq fun c => ⟨fun hn hp => hcons _ ⟨hp, hn⟩, fun hnp => (hdec c).resolve_left hnp⟩
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.1
    (ComputablePred.computable_iff_re_compl_re'.2 ⟨hre, hco⟩)
  have hfp : ∀ c, T.Provable (φ c) ↔ f c = true := fun c => by
    simpa using congrFun hfe c
  -- ...but then `f` separates "outputs 0" from "outputs 1"
  refine recursively_inseparable f hf ⟨fun c hc => (hfp c).1 (h0 c hc), fun c hc => ?_⟩
  have hn := h1 c hc
  have : ¬ T.Provable (φ c) := fun hp => hcons _ ⟨hp, hn⟩
  simpa [hfp c] using this

/-- **Corollary: incompleteness.** An effective, consistent, expressive system is not complete. -/
theorem incomplete (hE : T.Effective) (hcons : T.Consistent) (φ : Code → S) (hφ : Computable φ)
    (h0 : ∀ c : Code, c.eval 0 = Part.some 0 → T.Provable (φ c))
    (h1 : ∀ c : Code, c.eval 0 = Part.some 1 → T.Provable (T.neg (φ c))) : ¬ T.Complete :=
  fun hcomp =>
    let ⟨c, hc⟩ := T.godel_rosser hE hcons φ hφ h0 h1
    (hcomp (φ c)).elim hc.1 hc.2

/-- **Corollary: undecidability of provability** (Church 1936, the *Entscheidungsproblem*). In
an effective, consistent, expressive system there is no algorithm that tells which sentences
are theorems. -/
theorem provability_undecidable (hcons : T.Consistent) (φ : Code → S) (hφ : Computable φ)
    (h0 : ∀ c : Code, c.eval 0 = Part.some 0 → T.Provable (φ c))
    (h1 : ∀ c : Code, c.eval 0 = Part.some 1 → T.Provable (T.neg (φ c))) :
    ¬ ComputablePred T.Provable := by
  intro hdec
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.1 hdec
  have hfp : ∀ s, T.Provable s ↔ f s = true := fun s => by simpa using congrFun hfe s
  refine recursively_inseparable (fun c => f (φ c)) (hf.comp hφ)
    ⟨fun c hc => (hfp _).1 (h0 c hc), fun c hc => ?_⟩
  have : ¬ T.Provable (φ c) := fun hp => hcons _ ⟨hp, h1 c hc⟩
  simpa [hfp (φ c)] using this

end FormalSystem

/-! ## AND: drop any one hypothesis and the other three can hold

Three explicit systems. Each satisfies three of the four properties
(effective / consistent / expressive / complete) and necessarily fails the fourth. -/

namespace Holes

open FormalSystem

/-! ### Hole 1: give up consistency -/

/-- The system that proves everything. -/
def everythingProvable (S : Type) : FormalSystem S where
  Provable := fun _ => True
  neg := id

/-- It is effective, complete, and "proves" whatever you want expressed — and it is worthless:
it is inconsistent. An inconsistent system has no undecidable sentences. -/
theorem everythingProvable_spec (S : Type) [Primcodable S] [Nonempty S] :
    (everythingProvable S).Effective ∧ (everythingProvable S).Complete ∧
      (∀ s, (everythingProvable S).Provable s) ∧ ¬ (everythingProvable S).Consistent := by
  refine ⟨⟨?_, Computable.id⟩, fun _ => Or.inl trivial, fun _ => trivial, ?_⟩
  · have h : ComputablePred fun _ : S => True :=
      ComputablePred.computable_iff.2 ⟨fun _ => true, Computable.const true, by simp⟩
    exact h.to_re
  · exact fun h => h (Classical.arbitrary S) ⟨trivial, trivial⟩

/-! ### Hole 2: give up effectiveness — "truth" -/

/-- **Truth.** Sentences are pairs `(c, b)`, read "program `c` halts" if `b = true` and
"program `c` never halts" if `b = false`. A sentence is "provable" iff it is true. -/
def truth : FormalSystem (Code × Bool) where
  Provable := fun s => (Halts s.1 ↔ s.2 = true)
  neg := fun s => (s.1, !s.2)

/-- Truth is consistent. -/
theorem truth_consistent : truth.Consistent := by
  rintro ⟨c, b⟩ ⟨h1, h2⟩
  simp only [truth] at h1 h2
  cases b <;> simp_all

/-- Truth is complete (classically: every program halts or does not). -/
theorem truth_complete : truth.Complete := by
  rintro ⟨c, b⟩
  simp only [truth]
  by_cases h : Halts c <;> cases b <;> simp [h]

/-- **...but truth is not effective.** No machine lists exactly the true sentences. "The set of
truths" is a perfectly good complete, consistent, expressive theory; it just is not something
anyone can *use* as a formal system, because you cannot recognise its axioms. -/
theorem truth_not_effective : ¬ truth.Effective := by
  intro hE
  obtain ⟨c, hl, hp⟩ := truth.godel_first_true_but_unprovable hE (fun c => (c, false))
    (Computable.id.pair (Computable.const false)) (fun c h => by simpa [truth] using h)
  exact hp (by simpa [truth] using hl)

/-! ### Hole 3: give up expressiveness — a theory too weak to talk about programs -/

/-- A tiny system with two sentences, `true` and `false`; exactly `true` is provable. -/
def tiny : FormalSystem Bool where
  Provable := fun b => b = true
  neg := fun b => !b

/-- The tiny system is effective, consistent **and complete**. Gödel's theorem does not touch
it. Real-world examples of the same phenomenon are in `YesAndBut.Godel.Escapes`. -/
theorem tiny_spec : tiny.Effective ∧ tiny.Consistent ∧ tiny.Complete := by
  refine ⟨⟨?_, (Primrec.dom_finite _).to_comp⟩, ?_, ?_⟩
  · exact (ComputablePred.computable_iff.2 ⟨id, Computable.id, rfl⟩ : ComputablePred _).to_re
  · intro b; cases b <;> simp [tiny]
  · intro b; cases b <;> simp [tiny]

/-- **...but it cannot express what programs do.** No computable translation of "program `c`
outputs 0" into the tiny system is faithful in the sense Gödel's theorem requires. -/
theorem tiny_not_expressive (φ : Code → Bool) (hφ : Computable φ) :
    ¬ ((∀ c : Code, c.eval 0 = Part.some 0 → tiny.Provable (φ c)) ∧
       (∀ c : Code, c.eval 0 = Part.some 1 → tiny.Provable (tiny.neg (φ c)))) := by
  rintro ⟨h0, h1⟩
  exact tiny.incomplete tiny_spec.1 tiny_spec.2.1 φ hφ h0 h1 tiny_spec.2.2

end Holes

end YesAndBut
