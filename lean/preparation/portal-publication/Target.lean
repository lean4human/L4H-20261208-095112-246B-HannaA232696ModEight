import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-- Hanna's modulo-eight conjecture for OEIS A232696. -/
def wishpool_target_prop : Prop :=
  ∀ A : PowerSeries ℚ, PowerSeries.constantCoeff A = 1 →
    PowerSeries.derivative (R := ℚ) A =
      A.subst (PowerSeries.X * (PowerSeries.derivative (R := ℚ) A)⁻¹) →
    ∃ a : ℕ → ℤ,
      (∀ n : ℕ, (n.factorial : ℚ) * PowerSeries.coeff n A = (a n : ℚ)) ∧
      ∀ n : ℕ, 18 ≤ n → (8 : ℤ) ∣ a n
