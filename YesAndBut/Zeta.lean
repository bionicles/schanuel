/-
# The Riemann zeta function, `-1/2`, and the mirror

What does the zeta function have to do with any of this? Three precise things, and one
warning.

1. `ζ(0) = -1/2` (`zeta_at_zero`). True, and with no known bearing on halting or on Ω.
2. The number `1/2` in the Riemann hypothesis is the axis of a mirror. The reflection
   `s ↦ 1 - conj s` leaves a point where it is exactly when that point has real part `1/2`
   (`zeta_mirror_fixed_iff`). Zeros inside the critical strip come in mirrored pairs
   (`zeta_zero_mirror`). The Riemann hypothesis says every nontrivial zero sits **on** the
   mirror (`riemannHypothesis_iff_zeros_on_mirror`). This is the same picture as negation on
   `[0, 1]`, whose only fixed point is `1/2` (`graded_neg_fixed_iff`).
3. The Riemann hypothesis is a halting question: it is equivalent to "a certain explicit
   program never halts". That is cited (Davis, Matiyasevich and Robinson; a 744-state Turing
   machine by Matiyasevich, O'Rear and Aaronson), not proved here.

The warning: a shared constant is not a shared cause. Nothing here derives `-1/2`, or the
critical line, from computability.
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

namespace YesAndBut

/-- `ζ(0) = -1/2`. -/
theorem zeta_at_zero : riemannZeta 0 = -1 / 2 := riemannZeta_zero

/-- **The critical line is the mirror's axis.** The reflection `s ↦ 1 - conj s` fixes `s`
exactly when the real part of `s` is `1/2`. -/
theorem zeta_mirror_fixed_iff (s : ℂ) : 1 - (starRingEnd ℂ) s = s ↔ s.re = 1 / 2 := by
  constructor
  · intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  · intro h
    apply Complex.ext
    · simp
      linarith
    · simp

/-- **Zeros come in mirrored pairs.** Inside the critical strip, `1 - s` is a zero of zeta
exactly when `s` is. (Together with `ζ(conj s) = conj ζ(s)`, not used here, the zeros are
symmetric under the mirror `s ↦ 1 - conj s`.) -/
theorem zeta_zero_mirror {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannZeta (1 - s) = 0 ↔ riemannZeta s = 0 := by
  have key : ∀ t : ℂ, 0 < t.re → t.re < 1 → riemannZeta t = 0 → riemannZeta (1 - t) = 0 := by
    intro t ht0 ht1 hz
    have hne : ∀ n : ℕ, t ≠ -n := fun n h => by
      have h' := congrArg Complex.re h
      simp at h'
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hne1 : t ≠ 1 := fun h => by
      rw [h] at ht1
      simp at ht1
    rw [riemannZeta_one_sub hne hne1, hz, mul_zero]
  refine ⟨fun h => ?_, key s h0 h1⟩
  have h' := key (1 - s) (by simp; linarith) (by simp; linarith) h
  simpa using h'

/-- **The Riemann hypothesis, said with the mirror**: every nontrivial zero of zeta is a fixed
point of the reflection `s ↦ 1 - conj s`. (A restatement of Mathlib's `RiemannHypothesis`.) -/
theorem riemannHypothesis_iff_zeros_on_mirror :
    RiemannHypothesis ↔ ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      1 - (starRingEnd ℂ) s = s := by
  simp only [RiemannHypothesis, zeta_mirror_fixed_iff]

end YesAndBut
