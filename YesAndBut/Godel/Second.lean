/-
# Gödel: the second incompleteness theorem (the "consistency" result)

> A consistent system that can talk about its own proofs cannot prove its own consistency.

Following Hilbert–Bernays and Löb, the theorem is isolated from all coding details. We assume a
logic with implication and a formula-level operator `□A`, read "`A` is provable", such that

* **D1** if `⊢ A` then `⊢ □A`                 (the system can verify its own proofs),
* **D2** `⊢ □(A → B) → □A → □B`               (it knows it can use modus ponens),
* **D3** `⊢ □A → □□A`                         (it knows D1),
* **Diagonal lemma**: for every `A` there is a sentence `L` with `⊢ L ↔ (□L → A)`
  ("if I am provable then `A`").

**YES.** Then *Löb's theorem* holds (`lob`): if `⊢ □A → A` then already `⊢ A`. Taking `A = ⊥`
gives Gödel II (`godel_second`): if `⊢ ¬□⊥` — "I am consistent" — then `⊢ ⊥`.
Also the Gödel sentence `G ↔ ¬□G` is unprovable if the system is consistent
(`godel_sentence_unprovable`), and unrefutable if `□` is truthful (`godel_sentence_unrefutable`).

**AND.** The proof uses only `→`, modus ponens and the two axiom schemes `K` and `S` — the
*minimal implicational* fragment. No excluded middle, no double negation, not even
ex falso. Switching to intuitionistic or minimal logic is therefore **not** a way out.

**BUT.** Every hypothesis is needed, and the last section exhibits the sharpest example:
take "provable" to mean "true". Then D1–D3 all hold, the system is consistent, and it *does*
assert its own consistency. What fails is exactly the diagonal lemma (`truthModel_no_diagonal`)
— truth cannot be expressed inside the language (Tarski). Self-reference is the load-bearing
wall.
-/
module

public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace YesAndBut

/-- A logic with a provability operator satisfying the Hilbert–Bernays–Löb conditions. -/
structure ProvabilityLogic (F : Type*) where
  /-- Implication. -/
  imp : F → F → F
  /-- Falsehood. -/
  bot : F
  /-- `Pr A`: the system proves `A`. -/
  Pr : F → Prop
  /-- `box A`: the *sentence of the system* saying "`A` is provable". -/
  box : F → F
  /-- Modus ponens. -/
  mp : ∀ {A B}, Pr (imp A B) → Pr A → Pr B
  /-- Axiom scheme K: `A → B → A`. -/
  ax_k : ∀ A B, Pr (imp A (imp B A))
  /-- Axiom scheme S: `(A → B → C) → (A → B) → A → C`. -/
  ax_s : ∀ A B C, Pr (imp (imp A (imp B C)) (imp (imp A B) (imp A C)))
  /-- D1, necessitation. -/
  nec : ∀ {A}, Pr A → Pr (box A)
  /-- D2, distribution. -/
  dist : ∀ A B, Pr (imp (box (imp A B)) (imp (box A) (box B)))
  /-- D3, internal necessitation. -/
  four : ∀ A, Pr (imp (box A) (box (box A)))

namespace ProvabilityLogic

variable {F : Type*} (T : ProvabilityLogic F)

/-- The instance of the **diagonal lemma** needed for `A`: a sentence `L` that the system proves
equivalent to "if `L` is provable then `A`". -/
def HasLobSentence (A : F) : Prop :=
  ∃ L, T.Pr (T.imp L (T.imp (T.box L) A)) ∧ T.Pr (T.imp (T.imp (T.box L) A) L)

/-- `Con`: the sentence "falsehood is not provable", i.e. `□⊥ → ⊥`. -/
def Con : F := T.imp (T.box T.bot) T.bot

/-- The system is consistent if it does not prove falsehood. -/
def Consistent : Prop := ¬ T.Pr T.bot

/-! ### A little implicational logic -/

theorem imp_trans {A B C : F} (h1 : T.Pr (T.imp A B)) (h2 : T.Pr (T.imp B C)) :
    T.Pr (T.imp A C) :=
  T.mp (T.mp (T.ax_s A B C) (T.mp (T.ax_k _ A) h2)) h1

theorem s_rule {A B C : F} (h1 : T.Pr (T.imp A (T.imp B C))) (h2 : T.Pr (T.imp A B)) :
    T.Pr (T.imp A C) :=
  T.mp (T.mp (T.ax_s A B C) h1) h2

/-! ### YES -/

/-- **Löb's theorem.** If the system proves "if `A` is provable then `A` is true", then it
already proves `A`. A system can only trust its own proofs of `A` when it does not need to. -/
theorem lob (A : F) (hdiag : T.HasLobSentence A) (h : T.Pr (T.imp (T.box A) A)) : T.Pr A := by
  obtain ⟨L, h1, h2⟩ := hdiag
  -- □L → □(□L → A)
  have d1 : T.Pr (T.imp (T.box L) (T.box (T.imp (T.box L) A))) := T.mp (T.dist _ _) (T.nec h1)
  -- □L → □□L → □A
  have d3 : T.Pr (T.imp (T.box L) (T.imp (T.box (T.box L)) (T.box A))) :=
    T.imp_trans d1 (T.dist _ _)
  -- □L → □A
  have d5 : T.Pr (T.imp (T.box L) (T.box A)) := T.s_rule d3 (T.four L)
  -- □L → A
  have d6 : T.Pr (T.imp (T.box L) A) := T.imp_trans d5 h
  -- L, hence □L, hence A
  have d7 : T.Pr L := T.mp h2 d6
  exact T.mp d6 (T.nec d7)

/-- **Gödel's second incompleteness theorem.** If the system proves its own consistency, it is
inconsistent. -/
theorem godel_second (hdiag : T.HasLobSentence T.bot) (hcons : T.Consistent) : ¬ T.Pr T.Con :=
  fun h => hcons (T.lob T.bot hdiag h)

/-- **Nothing that implies consistency is provable.** If the system itself proves "`A` implies
that I am consistent", then it does not prove `A`.

This is the whole reason set theory cannot prove the value of a large busy beaver number. Take
`A` to be "the busy beaver number for 745 states is `N`". One 745-state machine searches for a
contradiction in set theory. Set theory can check, by running it, that this machine has not
halted within `N` steps, so it proves "`A` implies the machine never halts", which is "`A`
implies I am consistent". (That set theory can do this is cited, not formalised here.) -/
theorem unprovable_of_implies_con (hdiag : T.HasLobSentence T.bot) (hcons : T.Consistent) {A : F}
    (h : T.Pr (T.imp A T.Con)) : ¬ T.Pr A :=
  fun hA => T.godel_second hdiag hcons (T.mp h hA)

/-- **Gödel's first theorem, first half.** The sentence that says "I am not provable" is not
provable — assuming only consistency. (Note that a Gödel sentence `G ↔ ¬□G` is precisely a Löb
sentence for `⊥`.) -/
theorem godel_sentence_unprovable (G : F) (hG : T.Pr (T.imp G (T.imp (T.box G) T.bot)))
    (hcons : T.Consistent) : ¬ T.Pr G :=
  fun h => hcons (T.mp (T.mp hG h) (T.nec h))

/-- **Gödel's first theorem, second half.** The Gödel sentence is not refutable either, provided
the system's provability claims are truthful (`□A` provable only if `A` is) and its logic is
classical (double-negation elimination). Rosser's trick removes the truthfulness assumption;
see `FormalSystem.godel_rosser`. -/
theorem godel_sentence_unrefutable (G : F)
    (hG' : T.Pr (T.imp (T.imp (T.box G) T.bot) G))
    (dne : ∀ A, T.Pr (T.imp (T.imp (T.imp A T.bot) T.bot) A))
    (htruthful : ∀ A, T.Pr (T.box A) → T.Pr A) (hcons : T.Consistent) :
    ¬ T.Pr (T.imp G T.bot) := fun h =>
  -- from `¬□G → G` and `¬G`: `¬¬□G`, so `□G`, so `G`, so `⊥`
  hcons (T.mp h (htruthful G (T.mp (dne _) (T.imp_trans hG' h))))

end ProvabilityLogic

/-! ## BUT: where the hypotheses bite

Interpret formulas as actual propositions, "provable" as "true", and `□A` as `A` itself.
This "system" is consistent, satisfies D1–D3, and happily asserts its own consistency. -/

/-- The truth model: formulas are propositions, provable means true, `□A` means `A`. -/
def truthModel : ProvabilityLogic Prop where
  imp := fun A B => A → B
  bot := False
  Pr := fun A => A
  box := fun A => A
  mp := fun h a => h a
  ax_k := fun _ _ a _ => a
  ax_s := fun _ _ _ f g a => f a (g a)
  nec := fun a => a
  dist := fun _ _ f a => f a
  four := fun _ a => a

/-- The truth model is consistent... -/
theorem truthModel_consistent : truthModel.Consistent := fun h => h

/-- ...and proves its own consistency statement. -/
theorem truthModel_proves_con : truthModel.Pr truthModel.Con := fun h => h

/-- So Gödel II must fail for it, and the only hypothesis left to fail is the diagonal lemma:
there is no proposition `L` with `L ↔ (L → False)`. In words: *truth satisfies every law of
provability, but truth cannot refer to itself.* This is Tarski's undefinability theorem in
miniature — and it shows self-reference is exactly what Gödel's proof consumes. -/
theorem truthModel_no_diagonal : ¬ truthModel.HasLobSentence truthModel.bot := by
  rintro ⟨L, h1, h2⟩
  have hnl : ¬ L := fun hl => h1 hl hl
  exact hnl (h2 hnl)

end YesAndBut
