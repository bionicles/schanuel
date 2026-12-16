/-
# Turing: what he proved

The model of computation is Mathlib's `Nat.Partrec.Code` — a concrete syntax of programs for
the partial recursive functions, equivalent in power to Turing machines.
`c.eval n : Part ℕ` is "run program `c` on input `n`"; it has a value iff the run terminates.

**YES.** No total computable procedure with a strict yes/no output decides halting.
Three proofs are given, because they fail in instructively different ways when we later try
to wriggle out:

1. `no_two_valued_decider`   — via Rice's theorem (Mathlib).
2. `turing_diagonal`         — Turing's own argument, with an *explicit* inverter program built
                               by Kleene's recursion theorem ("the program asks `H` about itself
                               and does the opposite").
3. `every_clone_fools`       — the 1936 self-application form, where *every* program that behaves
                               like the inverter defeats `H`, not just one.

**AND.** Halting is *semi*-decidable (`halting_semidecidable`): you can always confirm a "yes".

**BUT.** Looping is not (`looping_not_semidecidable`), the set of programs on which a given `H`
is wrong is itself undecidable (`wrong_set_undecidable`), and none of this depends on how
programs are numbered (`exists_program_with_undecidable_halting_set`).
-/
module

public import Mathlib.Computability.Halting
public import Mathlib.Data.Fintype.Prod

@[expose] public section

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Denumerable

namespace YesAndBut

/-! ## The halting predicate -/

/-- Program `c` halts when started on the blank input `0`. -/
def Halts (c : Code) : Prop := (c.eval 0).Dom

/-- `H` is a correct yes/no halting decider: it says `true` exactly on the programs that halt. -/
def Decides (H : Code → Bool) : Prop := ∀ c, H c = true ↔ Halts c

/-! ## YES: Turing's theorem -/

/-- **The halting problem is undecidable** (Turing 1936). -/
theorem halting_undecidable : ¬ ComputablePred Halts :=
  ComputablePred.halting_problem 0

/-- The same statement in the shape people usually say it: no computable `H : Code → Bool`
is a correct halting decider. -/
theorem no_two_valued_decider (H : Code → Bool) (hH : Computable H) : ¬ Decides H := fun h =>
  halting_undecidable
    (ComputablePred.computable_iff.2 ⟨H, hH, funext fun c => propext (h c).symm⟩)

/-- **The inverter.** For any computable candidate `H` there is a program `d` that, on every
input, consults `H` *about its own source code* and then does the opposite:
if `H d` says "halts", `d` loops forever; if `H d` says "loops", `d` halts immediately.

Existence of such a self-referential program is Kleene's second recursion theorem. -/
theorem exists_inverter (H : Code → Bool) (hH : Computable H) :
    ∃ d : Code, ∀ n, d.eval n = bif H d then Part.none else Part.some 0 := by
  have hf : Partrec₂ fun (c : Code) (_ : ℕ) =>
      bif H c then (Part.none : Part ℕ) else Part.some 0 :=
    (Partrec.cond (hH.comp Computable.fst) Partrec.none (Partrec.const' (Part.some 0))).to₂
  obtain ⟨d, hd⟩ := fixed_point₂ hf
  exact ⟨d, fun n => congrFun hd n⟩

/-- **Turing's diagonal argument, with the witness.** Every computable yes/no `H` is wrong about
its own inverter: `H` says "halts" exactly when the inverter does not. -/
theorem turing_diagonal (H : Code → Bool) (hH : Computable H) :
    ∃ d : Code, (H d = true ↔ ¬ Halts d) := by
  obtain ⟨d, hd⟩ := exists_inverter H hH
  refine ⟨d, ?_⟩
  unfold Halts
  rw [hd 0]
  cases H d <;> simp

/-! ### The 1936 form: self-application, no recursion theorem needed -/

/-- Program `c` halts when run on (the number of) its own source code. -/
def SelfHalts (c : Code) : Prop := (c.eval (encode c)).Dom

/-- The classical diagonal program for `H`: on input `n`, decode `n` as a program, ask `H`
about it, and do the opposite. -/
theorem exists_diagonal (H : Code → Bool) (hH : Computable H) :
    ∃ D : Code, ∀ n, D.eval n = bif H (ofNat Code n) then Part.none else Part.some 0 := by
  have hf : Partrec fun n : ℕ => bif H (ofNat Code n) then (Part.none : Part ℕ) else Part.some 0 :=
    Partrec.cond (hH.comp (Computable.ofNat Code)) Partrec.none (Partrec.const' (Part.some 0))
  obtain ⟨D, hD⟩ := exists_code.1 (Partrec.nat_iff.1 hf)
  exact ⟨D, fun n => congrFun hD n⟩

/-- **Every program that behaves like the diagonal program defeats `H`.** Not just one unlucky
source text: any `c` computing the same function as `D` is misjudged by `H`. -/
theorem every_clone_fools (H : Code → Bool) (hH : Computable H) :
    ∃ D : Code, ∀ c : Code, c.eval = D.eval → (H c = true ↔ ¬ SelfHalts c) := by
  obtain ⟨D, hD⟩ := exists_diagonal H hH
  refine ⟨D, fun c hc => ?_⟩
  unfold SelfHalts
  rw [hc, hD (encode c), ofNat_encode]
  cases H c <;> simp

/-- Self-halting (Turing's original `K`) is undecidable. -/
theorem self_halting_undecidable (H : Code → Bool) (hH : Computable H) :
    ¬ ∀ c, H c = true ↔ SelfHalts c := fun h => by
  obtain ⟨D, hD⟩ := every_clone_fools H hH
  have h1 := hD D rfl
  have h2 := h D
  tauto

/-! ## AND: halting is semi-decidable -/

/-- **Halting is recursively enumerable**: there is a procedure that eventually says "yes" on
every halting program (run it and wait). It just never says "no". -/
theorem halting_semidecidable : REPred Halts :=
  ComputablePred.halting_problem_re 0

/-! ## BUT -/

/-- **Looping is not even semi-decidable.** No procedure eventually confirms every infinite loop.
The asymmetry is the whole story: "yes" has a finite witness (the run), "no" does not. -/
theorem looping_not_semidecidable : ¬ REPred fun c => ¬ Halts c :=
  ComputablePred.halting_problem_not_re 0

/-- The set of programs on which the candidate `H` gives the wrong answer — the programs that
"invert `H`". -/
def WrongOn (H : Code → Bool) (c : Code) : Prop := ¬ (H c = true ↔ Halts c)

/-- **Is "inverting `H`" itself decidable? No.** For *any* computable `H`, the set of programs
that `H` gets wrong is undecidable. Reason: if you could decide where `H` is wrong, you would
flip `H`'s answer exactly there and obtain a perfect decider.

So the pathological programs cannot be fenced off exactly. -/
theorem wrong_set_undecidable (H : Code → Bool) (hH : Computable H) :
    ¬ ComputablePred (WrongOn H) := by
  intro hW
  obtain ⟨W, hWc, hWeq⟩ := ComputablePred.computable_iff.1 hW
  refine no_two_valued_decider (fun c => xor (H c) (W c)) ?_ ?_
  · exact (Primrec.dom_finite (fun p : Bool × Bool => xor p.1 p.2)).to_comp.comp (hH.pair hWc)
  · intro c
    have hw : WrongOn H c ↔ W c = true := by rw [hWeq]
    unfold WrongOn at hw
    by_cases hh : Halts c <;> cases hHc : H c <;> cases hWc' : W c <;> simp_all

/-- **Behaving like a given program is undecidable** (an instance of Rice's theorem). In
particular, for the inverter `d` of any `H`: no algorithm recognises all the programs that
compute the same function as `d`. You can blacklist one source text; you cannot blacklist
the behaviour. -/
theorem clones_undecidable (d : Code) : ¬ ComputablePred fun c : Code => c.eval = d.eval := by
  intro h
  have key := (ComputablePred.rice₂ {c | c.eval = d.eval}
    (fun cf cg e => by simp only [Set.mem_ofPred_eq, e])).1 h
  rcases key with h0 | h1
  · exact (Set.eq_empty_iff_forall_notMem.1 h0 d) rfl
  · have hz : Code.zero.eval = d.eval := (Set.eq_univ_iff_forall.1 h1) Code.zero
    have hs : Code.succ.eval = d.eval := (Set.eq_univ_iff_forall.1 h1) Code.succ
    have h01 : Code.zero.eval 0 = Code.succ.eval 0 := by rw [hz, hs]
    simp [eval, pure, PFun.pure] at h01

/-- **Rice's theorem**, restated: *every* property of programs that depends only on behaviour
(what function is computed), and that some program has and some program lacks, is undecidable.
Any behavioural definition of "pathological" falls under this. -/
theorem behavioural_property_undecidable (C : Set Code)
    (hC : ∀ cf cg : Code, cf.eval = cg.eval → (cf ∈ C ↔ cg ∈ C))
    (c_in : Code) (h_in : c_in ∈ C) (c_out : Code) (h_out : c_out ∉ C) :
    ¬ ComputablePred fun c => c ∈ C := by
  intro h
  rcases (ComputablePred.rice₂ C hC).1 h with h0 | h1
  · exact (Set.eq_empty_iff_forall_notMem.1 h0 c_in) h_in
  · exact h_out ((Set.eq_univ_iff_forall.1 h1) c_out)

/-- **It is not an artefact of how programs are numbered.** There is one *single* program `u`
(a universal one) whose halting set — the set of *inputs* on which it halts — is undecidable.
No quantification over programs, no Gödel numbering of programs in the statement at all. -/
theorem exists_program_with_undecidable_halting_set :
    ∃ u : Code, ¬ ComputablePred fun n : ℕ => (u.eval n).Dom := by
  have hf : Partrec fun n : ℕ => (ofNat Code n).eval 0 :=
    eval_part.comp (Computable.ofNat Code) (Computable.const 0)
  obtain ⟨u, hu⟩ := exists_code.1 (Partrec.nat_iff.1 hf)
  refine ⟨u, fun h => ?_⟩
  obtain ⟨g, hg, hge⟩ := ComputablePred.computable_iff.1 h
  refine no_two_valued_decider (fun c => g (encode c)) (hg.comp Computable.encode) fun c => ?_
  have h1 : (u.eval (encode c)).Dom ↔ g (encode c) = true := by
    simpa using congrFun hge (encode c)
  rw [← h1, hu]
  simp [Halts]

end YesAndBut
