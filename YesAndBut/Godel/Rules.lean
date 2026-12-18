/-
# Could we just be wrong? What if the rules are wrong?

Three different worries hide in that question.

## 1. "A step in the proof is wrong."

The proofs in this repository are checked by Lean's kernel. The classical theorems have also
been checked, independently, in other proof assistants over forty years. What a machine check
cannot do is confirm that a *statement* means what we say it means. That is where a mistake
would be, and it is why the explainers list what is assumed and what is cited.

## 2. "The rules of logic are wrong."

Then ask which rules the proof uses. Gödel's second theorem, as proved in `Second.lean`, uses

* modus ponens,
* weakening (the K axiom): a hypothesis may go unused,
* the S axiom, which contains **contraction**: a hypothesis may be used twice
  (`ProvabilityLogic.contraction`),
* the three derivability conditions and one self-referential sentence.

It uses no excluded middle, no axiom of choice, and no "from a contradiction, anything".

So try removing each ingredient.

* **Remove self-reference.** The theorem fails (`truthModel_no_diagonal`, earlier file).
* **Remove contraction.** The theorem fails. In three-valued Łukasiewicz logic every other
  rule holds, a sentence equivalent to its own negation exists, the system is consistent,
  **and it proves its own consistency** (`godel_second_needs_contraction`). Put contraction
  back and the theorem returns (`ContractionFreeLogic.godel_second_of_contraction`). The
  self-referential sentence sits at the middle value: the third value, again.
* **Remove explosion.** Explosion was never used. But without it "inconsistent" no longer
  means "worthless", and Gödel's dilemma — incomplete or inconsistent — can be resolved the
  other way: a system that is complete, mechanical and expressive, and that says both yes and
  no about some sentences without saying everything (`glut_spec`).

Each exit is real. Each has a price, stated next to it.

## 3. "Arithmetic itself is inconsistent and nobody has noticed."

This cannot be excluded from inside: that is what the second theorem says. See the explainer
for the evidence and for what would survive. One point is a theorem here: Turing's result does
not rest on anyone's belief in consistency. For any proposed decider, the program it gets
wrong is constructed explicitly (`turing_diagonal`) and the failure can be observed by running
it.
-/
module

public import YesAndBut.Diagonal
public import YesAndBut.Godel.Incompleteness
public import YesAndBut.Godel.Second

@[expose] public section

open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace YesAndBut

/-! ## The S axiom contains contraction -/

namespace ProvabilityLogic

variable {F : Type*} (T : ProvabilityLogic F)

/-- `A → A` is provable. -/
theorem imp_self (A : F) : T.Pr (T.imp A A) :=
  T.mp (T.mp (T.ax_s A (T.imp A A) A) (T.ax_k A (T.imp A A))) (T.ax_k A A)

/-- **Contraction** is derivable from the K and S axioms: a hypothesis that is available once
is available twice. -/
theorem contraction (A B : F) : T.Pr (T.imp (T.imp A (T.imp A B)) (T.imp A B)) :=
  T.s_rule (T.ax_s A A B) (T.mp (T.ax_k _ _) (T.imp_self A))

end ProvabilityLogic

/-! ## A logic without contraction -/

/-- A provability logic **without contraction**. Everything in `ProvabilityLogic` except the S
axiom, which is replaced by its two harmless parts: chaining (B) and exchange (C). What is left
out is the permission to use a hypothesis twice. -/
structure ContractionFreeLogic (F : Type*) where
  /-- Implication. -/
  imp : F → F → F
  /-- Falsehood. -/
  bot : F
  /-- `Pr A`: the system proves `A`. -/
  Pr : F → Prop
  /-- `box A`: the sentence "`A` is provable". -/
  box : F → F
  /-- Modus ponens. -/
  mp : ∀ {A B}, Pr (imp A B) → Pr A → Pr B
  /-- Weakening (K): `A → B → A`. -/
  ax_k : ∀ A B, Pr (imp A (imp B A))
  /-- Chaining (B): `(B → C) → (A → B) → A → C`. -/
  ax_b : ∀ A B C, Pr (imp (imp B C) (imp (imp A B) (imp A C)))
  /-- Exchange (C): `(A → B → C) → B → A → C`. -/
  ax_c : ∀ A B C, Pr (imp (imp A (imp B C)) (imp B (imp A C)))
  /-- D1, necessitation. -/
  nec : ∀ {A}, Pr A → Pr (box A)
  /-- D2, distribution. -/
  dist : ∀ A B, Pr (imp (box (imp A B)) (imp (box A) (box B)))
  /-- D3, internal necessitation. -/
  four : ∀ A, Pr (imp (box A) (box (box A)))

namespace ContractionFreeLogic

variable {F : Type*} (T : ContractionFreeLogic F)

/-- A sentence `L` provably equivalent to "if `L` is provable then `A`". -/
def HasLobSentence (A : F) : Prop :=
  ∃ L, T.Pr (T.imp L (T.imp (T.box L) A)) ∧ T.Pr (T.imp (T.imp (T.box L) A) L)

/-- "Falsehood is not provable." -/
def Con : F := T.imp (T.box T.bot) T.bot

/-- The system does not prove falsehood. -/
def Consistent : Prop := ¬ T.Pr T.bot

/-- **Contraction**: a hypothesis may be used twice. -/
def Contraction : Prop := ∀ A B, T.Pr (T.imp (T.imp A (T.imp A B)) (T.imp A B))

theorem imp_trans {A B C : F} (h1 : T.Pr (T.imp A B)) (h2 : T.Pr (T.imp B C)) :
    T.Pr (T.imp A C) :=
  T.mp (T.mp (T.ax_b A B C) h2) h1

/-- **With contraction, Löb's theorem returns.** -/
theorem lob_of_contraction (hc : T.Contraction) (A : F) (hdiag : T.HasLobSentence A)
    (h : T.Pr (T.imp (T.box A) A)) : T.Pr A := by
  obtain ⟨L, h1, h2⟩ := hdiag
  have d1 : T.Pr (T.imp (T.box L) (T.box (T.imp (T.box L) A))) := T.mp (T.dist _ _) (T.nec h1)
  have d3 : T.Pr (T.imp (T.box L) (T.imp (T.box (T.box L)) (T.box A))) :=
    T.imp_trans d1 (T.dist _ _)
  -- the one place a hypothesis (`box L`) is used twice
  have c1 : T.Pr (T.imp (T.box (T.box L)) (T.imp (T.box L) (T.box A))) := T.mp (T.ax_c _ _ _) d3
  have c2 : T.Pr (T.imp (T.box L) (T.imp (T.box L) (T.box A))) := T.imp_trans (T.four L) c1
  have d5 : T.Pr (T.imp (T.box L) (T.box A)) := T.mp (hc _ _) c2
  have d6 : T.Pr (T.imp (T.box L) A) := T.imp_trans d5 h
  have d7 : T.Pr L := T.mp h2 d6
  exact T.mp d6 (T.nec d7)

/-- **With contraction, Gödel's second theorem returns.** -/
theorem godel_second_of_contraction (hc : T.Contraction) (hdiag : T.HasLobSentence T.bot)
    (hcons : T.Consistent) : ¬ T.Pr T.Con :=
  fun h => hcons (T.lob_of_contraction hc T.bot hdiag h)

end ContractionFreeLogic

/-! ## The three-valued model -/

/-- Łukasiewicz implication on three values. Reading `yes`, `unknown`, `no` as 1, ½, 0, it is
`min 1 (1 - a + b)`. -/
def Three.limp : Three → Three → Three
  | .yes, .yes => .yes
  | .yes, .unknown => .unknown
  | .yes, .no => .no
  | .unknown, .yes => .yes
  | .unknown, .unknown => .yes
  | .unknown, .no => .unknown
  | .no, _ => .yes

/-- **Three-valued Łukasiewicz logic, with "provable" read as "has the value yes".** Every rule
of a provability logic holds here except contraction. -/
def lukasiewicz : ContractionFreeLogic Three where
  imp := Three.limp
  bot := .no
  Pr := fun a => a = .yes
  box := id
  mp := by
    intro A B h1 h2
    subst h2
    cases B <;> first | rfl | exact absurd h1 (by decide)
  ax_k := by intro A B; cases A <;> cases B <;> rfl
  ax_b := by intro A B C; cases A <;> cases B <;> cases C <;> rfl
  ax_c := by intro A B C; cases A <;> cases B <;> cases C <;> rfl
  nec := fun h => h
  dist := by intro A B; cases A <;> cases B <;> rfl
  four := by intro A; cases A <;> rfl

/-- It is consistent: falsehood does not have the value yes. -/
theorem lukasiewicz_consistent : lukasiewicz.Consistent := by
  intro h
  have h' : Three.no = Three.yes := h
  exact absurd h' (by decide)

/-- It proves its own consistency. -/
theorem lukasiewicz_proves_con : lukasiewicz.Pr lukasiewicz.Con := rfl

/-- It has the self-referential sentence: `unknown` is equivalent to its own negation. -/
theorem lukasiewicz_has_godel_sentence : lukasiewicz.HasLobSentence lukasiewicz.bot :=
  ⟨.unknown, rfl, rfl⟩

/-- Contraction fails in it. -/
theorem lukasiewicz_no_contraction : ¬ lukasiewicz.Contraction := by
  intro h
  have h' : Three.limp (Three.limp .unknown (Three.limp .unknown .no))
      (Three.limp .unknown .no) = Three.yes := h .unknown .no
  exact absurd h' (by decide)

/-- **Gödel's second theorem needs contraction.** There is a system satisfying modus ponens,
weakening, chaining, exchange and all three derivability conditions, containing a sentence
equivalent to its own unprovability, which is consistent **and proves its own consistency**.
The one thing it lacks is contraction. -/
theorem godel_second_needs_contraction :
    ∃ T : ContractionFreeLogic Three,
      T.HasLobSentence T.bot ∧ T.Consistent ∧ T.Pr T.Con ∧ ¬ T.Contraction :=
  ⟨lukasiewicz, lukasiewicz_has_godel_sentence, lukasiewicz_consistent, lukasiewicz_proves_con,
    lukasiewicz_no_contraction⟩

/-! ## Without explosion: inconsistent is not the same as worthless -/

namespace Holes

/-- The **glut system**. Its sentences are "program `c` outputs 0" and their negations. It
asserts every positive sentence, and it asserts a negation "`c` does not output 0" whenever it
sees `c` output 1. On a program that outputs 1 it therefore says both yes and no. -/
def glut : FormalSystem (Code × Bool) where
  Provable := fun p => p.2 = true ∨ p.1.eval 0 = Part.some 1
  neg := fun p => (p.1, !p.2)

/-- **A system can be inconsistent without proving everything**, and then it can have all three
properties Gödel's theorem says a consistent system cannot combine: its theorems can be listed
by a machine, it decides every sentence, and it is expressive. The price is in the last two
clauses: it contradicts itself, and it asserts "outputs 0" of every program, true or not. -/
theorem glut_spec :
    glut.Effective ∧ glut.Complete ∧
    (∀ c : Code, c.eval 0 = Part.some 0 → glut.Provable (c, true)) ∧
    (∀ c : Code, c.eval 0 = Part.some 1 → glut.Provable (glut.neg (c, true))) ∧
    ¬ glut.Consistent ∧ ∃ s, ¬ glut.Provable s := by
  refine ⟨⟨?_, ?_⟩, ?_, fun _ _ => Or.inl rfl, fun c hc => Or.inr hc, ?_, ?_⟩
  · -- the theorems can be listed: say yes at once on positive sentences, else run the program
    have htest : Partrec₂ fun (_ : Code × Bool) (v : ℕ) =>
        Part.assert (v = 1) fun _ => Part.some () := by
      have h : REPred fun q : (Code × Bool) × ℕ => q.2 = 1 :=
        ComputablePred.to_re (ComputablePred.computable_iff.2
          ⟨fun q => decide (q.2 = 1),
            Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 1), by
              funext q
              simp⟩)
      exact h
    have hrun : Partrec fun p : Code × Bool =>
        (p.1.eval 0).bind fun v => Part.assert (v = 1) fun _ => Part.some () :=
      (eval_part.comp Computable.fst (Computable.const 0)).bind htest
    have hall : Partrec fun p : Code × Bool =>
        cond p.2 (Part.some ()) ((p.1.eval 0).bind fun v =>
          Part.assert (v = 1) fun _ => Part.some ()) :=
      Partrec.cond Computable.snd (Computable.const ()).partrec hrun
    refine hall.dom_re.of_eq fun p => ?_
    obtain ⟨c, b⟩ := p
    cases b
    · simp [glut, Part.eq_some_iff, Part.dom_iff_mem]
    · simp [glut]
  · exact Computable.fst.pair (Primrec.not.to_comp.comp Computable.snd)
  · intro p
    obtain ⟨c, b⟩ := p
    cases b
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Or.inl rfl)
  · intro h
    exact h (Code.const 1, true) ⟨Or.inl rfl, Or.inr (eval_const 1 0)⟩
  · refine ⟨(Code.const 0, false), ?_⟩
    rintro (h | h)
    · exact Bool.noConfusion h
    · rw [eval_const] at h
      exact absurd (Part.some_inj.1 h) (by decide)

end Holes

end YesAndBut
