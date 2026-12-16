/-
What does Lean do if zero and not are declared to be the same function?

This file is an experiment. It is deliberately NOT part of the `YesAndBut` library, because
experiment 2 adds an inconsistent axiom. Run it with

    lake env lean experiments/ZeroIsNot.lean

The library proves the same facts without any axiom:
`YesAndBut.not_ne_const_false` and `YesAndBut.everything_follows_if_not_is_const_false`.
-/
import Mathlib.Logic.Function.Basic

/-! ## Experiment 1: just ask

Lean rejects the question. It has no meaning for the numeral `0` at the type `Prop → Prop`
of operators on propositions. `#check_failure` reports the error without stopping the file. -/

#check_failure (Not = 0)

/-! ## Experiment 2: force it

Declare, as an axiom, that `Not` is the "zero" operator that sends every proposition to
`False`. Lean accepts the declaration. It also accepts the proof below. -/

axiom zero_is_not : Not = fun _ : Prop => False

theorem one_eq_two : (1 : Nat) = 2 := by
  have h : (¬False) = False := congrFun zero_is_not False
  exact (h.mp not_false).elim

/-! Lean names the culprit. -/

#print axioms one_eq_two
