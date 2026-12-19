import Mathlib

/-!
# Radial integrals in two and three dimensions

`∫_{ℝ²} G(|k|) d²k = 2π ∫₀^∞ r G(r) dr`: the polar-coordinate step used for the
transverse momentum integrals in the Casimir computation. Derived from Mathlib's
general formula for integrals of radial functions over a finite-dimensional
space (`integral_fun_norm_addHaar`) and the area of the unit disk.

`∫_{ℝ³} G(|k|) d³k = 4π ∫₀^∞ r² G(r) dr`: the same step for the momentum integrals
of a three-dimensional thermal gas.
-/

open Real MeasureTheory Set Metric

namespace StringTheory

theorem integral_radial_fin_two (G : ℝ → ℝ) :
    ∫ k : EuclideanSpace ℝ (Fin 2), G ‖k‖ = 2 * π * ∫ r in Ioi 0, r * G r := by
  rw [integral_fun_norm_addHaar volume G]
  simp only [Measure.real, EuclideanSpace.volume_ball, finrank_euclideanSpace, Fintype.card_fin,
    Nat.add_one_sub_one, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [show (2 : ℝ) / 2 + 1 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
    Real.sq_sqrt pi_pos.le, mul_one, div_one, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal pi_pos.le]
  ring

theorem integral_radial_fin_three (G : ℝ → ℝ) :
    ∫ k : EuclideanSpace ℝ (Fin 3), G ‖k‖ = 4 * π * ∫ r in Ioi 0, r ^ 2 * G r := by
  rw [integral_fun_norm_addHaar volume G]
  simp only [Measure.real, EuclideanSpace.volume_ball_fin_three, finrank_euclideanSpace,
    Fintype.card_fin, Nat.add_one_sub_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

end StringTheory
