/-
# The computers we can actually build

"How would you build a better computer than the tape machine?" Start with what has been built.

**YES, every real machine has a decidable halting problem.** A machine with finitely many
possible states either halts within (number of states + 1) ticks or never halts
(`halts_within_card`). So halting is decided by a counter (`decideHalts_correct`). No
diagonal argument stands in the way, because the decider is allowed to be bigger than the
machine it judges.

**AND so "a better computer" is a real, provable thing.** Add memory and you get a machine
that can settle questions about every smaller machine. The tape machine is where that ladder
ends up if you never stop adding memory.

**BUT the counter is astronomically long.** A machine with `n` bits of memory has `2 ^ n` states
(`card_memory`). For any computer worth owning, "wait `2 ^ n` ticks" is decidable in principle
and impossible in practice. Undecidability for the ideal machine shows up as infeasibility for
the real one.

So the tape machine is not the modest baseline to improve on. It is an idealisation nobody has
built: unlimited memory, unlimited time. A machine *beyond* it would have to out-do something
that is already out of reach.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace YesAndBut

namespace FiniteMachine

variable {S : Type}

/-- One tick of the clock. `none` means "has halted", and a halted machine stays halted. -/
def tick (step : S → Option S) : Option S → Option S := fun o => o.bind step

/-- Where the machine is after `k` ticks, when started in state `s`. -/
def run (step : S → Option S) (k : ℕ) (s : S) : Option S := (tick step)^[k] (some s)

/-- The machine, started in state `s`, eventually halts. -/
def Halts (step : S → Option S) (s : S) : Prop := ∃ k, run step k s = none

/-- Once halted, always halted. -/
theorem run_none_of_le {step : S → Option S} {s : S} {k k' : ℕ} (h : run step k s = none)
    (hk : k ≤ k') : run step k' s = none := by
  have h1 : run step k' s = (tick step)^[k' - k] (run step k s) := by
    unfold run
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  rw [h1, h]
  exact Function.iterate_fixed rfl _

/-- **A finite machine halts quickly or not at all.** If a machine with finitely many states
ever halts, it halts within (number of states + 1) ticks. A longer run would have to revisit a
state, and a machine that revisits a state is in a loop. -/
theorem halts_within_card [Fintype S] {step : S → Option S} {s : S} (h : Halts step s) :
    run step (Fintype.card S + 1) s = none := by
  classical
  -- the first moment of halting
  obtain ⟨k, hspec, hmin⟩ : ∃ k, run step k s = none ∧ ∀ m < k, run step m s ≠ none :=
    ⟨Nat.find h, Nat.find_spec h, fun m hm => Nat.find_min h hm⟩
  -- before that moment, no configuration repeats
  have key : ∀ i j, i < j → j < k → run step i s ≠ run step j s := by
    intro i j hij hjk heq
    have h2 : run step k s = (tick step)^[k - j] (run step j s) := by
      unfold run
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    have h3 : run step (k - j + i) s = (tick step)^[k - j] (run step i s) := by
      unfold run
      rw [← Function.iterate_add_apply]
    have h1 : run step (k - j + i) s = none := by
      rw [h3, heq, ← h2]
      exact hspec
    exact hmin (k - j + i) (by omega) h1
  have hinj : Function.Injective fun i : Fin k => run step i s := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (fun hv : a.val = b.val => hne (Fin.ext hv)) with hlt | hgt
    · exact key a b hlt b.2 hab
    · exact key b a hgt a.2 hab.symm
  have hk : k ≤ Fintype.card S + 1 := by
    simpa using Fintype.card_le_of_injective _ hinj
  exact run_none_of_le hspec hk

/-- The halting decider for a finite machine: run it for (number of states + 1) ticks and
look. This is an ordinary program. -/
def decideHalts [Fintype S] (step : S → Option S) (s : S) : Bool :=
  (run step (Fintype.card S + 1) s).isNone

/-- **Halting is decidable for every machine with finitely many states.** -/
theorem decideHalts_correct [Fintype S] (step : S → Option S) (s : S) :
    decideHalts step s = true ↔ Halts step s := by
  unfold decideHalts
  rw [Option.isNone_iff_eq_none]
  exact ⟨fun h => ⟨_, h⟩, halts_within_card⟩

/-- **BUT: the wait is exponential in the memory.** A machine with `n` bits of memory has
`2 ^ n` states. -/
theorem card_memory (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

/-! ### Two machines with three bits of memory -/

/-- Counts up from its starting value and halts on overflow. -/
def counter : Fin 8 → Option (Fin 8) := fun i => if i = 7 then none else some (i + 1)

/-- Counts up and wraps around, forever. -/
def spinner : Fin 8 → Option (Fin 8) := fun i => some (i + 1)

/-- The decider says the counter halts. -/
theorem counter_halts : decideHalts counter 0 = true := by decide

/-- The decider says the spinner never halts. -/
theorem spinner_loops : decideHalts spinner 0 = false := by decide

end FiniteMachine

end YesAndBut
