import Mathlib

/-!
# Radial integrals in the plane

`∫_{ℝ²} G(|k|) d²k = 2π ∫₀^∞ r G(r) dr`: the polar-coordinate step used for the
transverse momentum integrals in the Casimir computation. Derived from Mathlib's
general formula for integrals of radial functions over a finite-dimensional
space (`integral_fun_norm_addHaar`) and the area of the unit disk.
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

end StringTheory
