import Mathlib

/-!
# The Bose–Einstein and Fermi–Dirac integrals

The integrals behind the thermodynamics of a hot gas of massless particles:

* `integral_bose`:  `∫₀^∞ x³/(eˣ - 1) dx = π⁴/15`
* `integral_fermi`: `∫₀^∞ x³/(eˣ + 1) dx = 7π⁴/120`
* `integral_bose_log`:  `∫₀^∞ -x² log(1 - e⁻ˣ) dx = π⁴/45`
* `integral_fermi_log`: `∫₀^∞ x² log(1 + e⁻ˣ) dx = 7π⁴/360`

The bosonic integrals are expanded in powers of `e⁻ˣ` and integrated term by term, which
gives multiples of `ζ(4) = π⁴/90`. The fermionic ones follow from

    1/(eˣ + 1) = 1/(eˣ - 1) - 2/(e²ˣ - 1),
    log(1 + e⁻ˣ) = log(1 - e⁻²ˣ) - log(1 - e⁻ˣ)

by rescaling `x`, which is where the factor `7/8 = 1 - 1/8` comes from.
-/

open Real MeasureTheory Set

namespace StringTheory.Thermal

theorem integral_pow_mul_exp (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x ^ k * exp (-(b * x)) = k.factorial / b ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := b) (by positivity) hb
  simp only [add_sub_cancel_right, rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  rw [h, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, rpow_natCast, one_div, inv_pow]
  ring

theorem integrableOn_pow_mul_exp (k : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => x ^ k * exp (-(b * x))) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_pow_mul_exp k hb]
  positivity

/-- `ζ(4) = π⁴/90`, with the sum starting at `n + 1`. -/
theorem hasSum_zeta_four_succ : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 4) (π ^ 4 / 90) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_four
  simpa using h

/-- Term-by-term integration of `Σ aₙ xᵏ e^{-(n+1)x}` when the integrals are `c/(n+1)⁴`. -/
theorem integral_of_series {k : ℕ} {a : ℕ → ℝ} {c : ℝ} {F : ℝ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hac : ∀ n, a n * (k.factorial / ((n : ℝ) + 1) ^ (k + 1)) = c * (1 / ((n : ℝ) + 1) ^ 4))
    (hF : ∀ x ∈ Ioi (0 : ℝ), HasSum (fun n => a n * (x ^ k * exp (-(((n : ℝ) + 1) * x)))) (F x)) :
    ∫ x in Ioi (0 : ℝ), F x = c * (π ^ 4 / 90) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hval : ∀ n : ℕ, ∫ x in Ioi (0 : ℝ), a n * (x ^ k * exp (-(((n : ℝ) + 1) * x)))
      = c * (1 / ((n : ℝ) + 1) ^ 4) := fun n => by
    rw [integral_const_mul, integral_pow_mul_exp k (hpos n), hac]
  have hnorm : ∀ n : ℕ, ∫ x in Ioi (0 : ℝ), ‖a n * (x ^ k * exp (-(((n : ℝ) + 1) * x)))‖
      = c * (1 / ((n : ℝ) + 1) ^ 4) := fun n => by
    rw [← hval n]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx' : (0 : ℝ) < x := hx
    have := ha n
    exact Real.norm_of_nonneg (by positivity)
  have hz := hasSum_zeta_four_succ.mul_left c
  have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (n : ℕ) x => a n * (x ^ k * exp (-(((n : ℝ) + 1) * x))))
    (fun n => (integrableOn_pow_mul_exp k (hpos n)).const_mul (a n))
    (by simp only [hnorm]; exact hz.summable)
  simp only [hval] at h
  rw [← hz.unique h |>.symm]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx => (hF x hx).tsum_eq.symm

theorem exp_neg_succ_mul (n : ℕ) (x : ℝ) : exp (-(((n : ℝ) + 1) * x)) = exp (-x) ^ (n + 1) := by
  rw [← exp_natCast_mul]; push_cast; ring_nf

/-! ### Bosons -/

/-- `∫₀^∞ x³/(eˣ - 1) dx = π⁴/15`. -/
theorem integral_bose : ∫ x in Ioi (0 : ℝ), x ^ 3 / (exp x - 1) = π ^ 4 / 15 := by
  rw [integral_of_series (k := 3) (a := fun _ => 1) (c := 6) (fun _ => zero_le_one)
    (fun n => by norm_num [Nat.factorial]; ring) (fun x hx => ?_)]
  · ring
  · have hx' : (0 : ℝ) < x := hx
    have h1 : exp (-x) < 1 := by rw [exp_lt_one_iff]; linarith
    have h := ((hasSum_geometric_of_lt_one (exp_pos (-x)).le h1).mul_left (x ^ 3 * exp (-x)))
    convert h using 1
    · ext n; rw [exp_neg_succ_mul]; ring
    · have : exp x - 1 ≠ 0 := by have := add_one_lt_exp hx'.ne'; linarith
      have h2 : 1 - exp (-x) ≠ 0 := by linarith
      have h3 : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
      rw [← div_eq_mul_inv, div_eq_div_iff this h2]
      linear_combination (-x ^ 3) * h3

/-- `∫₀^∞ -x² log(1 - e⁻ˣ) dx = π⁴/45`. -/
theorem integral_bose_log :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * -log (1 - exp (-x)) = π ^ 4 / 45 := by
  rw [integral_of_series (k := 2) (a := fun n => 1 / ((n : ℝ) + 1)) (c := 2)
    (fun _ => by positivity) (fun n => by norm_num [Nat.factorial]; field_simp) (fun x hx => ?_)]
  · ring
  · have hx' : (0 : ℝ) < x := hx
    have h1 : |exp (-x)| < 1 := by rw [abs_of_pos (exp_pos _), exp_lt_one_iff]; linarith
    convert (hasSum_pow_div_log_of_abs_lt_one h1).mul_left (x ^ 2) using 1
    ext n; rw [exp_neg_succ_mul]; ring

/-! ### Fermions -/

/-- `∫₀^∞ x³/(eˣ + 1) dx = 7π⁴/120`, which is `7/8` of the bosonic value. -/
theorem integral_fermi : ∫ x in Ioi (0 : ℝ), x ^ 3 / (exp x + 1) = 7 * π ^ 4 / 120 := by
  have hB := integral_bose
  have hs := integral_comp_mul_left_Ioi (fun x : ℝ => x ^ 3 / (exp x - 1)) 0 two_pos
  rw [mul_zero, hB, smul_eq_mul] at hs
  have i1 := Integrable.of_integral_ne_zero (hB.trans_ne (by positivity))
  have i2 := Integrable.of_integral_ne_zero (hs.trans_ne (by positivity))
  have key : ∫ x in Ioi (0 : ℝ), x ^ 3 / (exp x + 1) = ∫ x in Ioi (0 : ℝ),
      (x ^ 3 / (exp x - 1) - 1 / 4 * ((2 * x) ^ 3 / (exp (2 * x) - 1))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx' : (0 : ℝ) < x := hx
    have h1 : exp x - 1 ≠ 0 := by have := add_one_lt_exp hx'.ne'; linarith
    have h2 : exp x + 1 ≠ 0 := by positivity
    have h3 : exp (2 * x) - 1 = (exp x - 1) * (exp x + 1) := by
      rw [two_mul, exp_add]; ring
    simp only [h3]
    field_simp
    ring
  rw [key, integral_sub i1 (i2.const_mul _), integral_const_mul, hB, hs]
  ring

/-- `∫₀^∞ x² log(1 + e⁻ˣ) dx = 7π⁴/360`, which is `7/8` of the bosonic value. -/
theorem integral_fermi_log :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * log (1 + exp (-x)) = 7 * π ^ 4 / 360 := by
  have hB := integral_bose_log
  have hs := integral_comp_mul_left_Ioi (fun x : ℝ => x ^ 2 * -log (1 - exp (-x))) 0 two_pos
  rw [mul_zero, hB, smul_eq_mul] at hs
  have i1 := Integrable.of_integral_ne_zero (hB.trans_ne (by positivity))
  have i2 := Integrable.of_integral_ne_zero (hs.trans_ne (by positivity))
  have key : ∫ x in Ioi (0 : ℝ), x ^ 2 * log (1 + exp (-x)) = ∫ x in Ioi (0 : ℝ),
      (x ^ 2 * -log (1 - exp (-x)) - 1 / 4 * ((2 * x) ^ 2 * -log (1 - exp (-(2 * x))))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx' : (0 : ℝ) < x := hx
    have h1 : 1 - exp (-x) ≠ 0 := by
      have : exp (-x) < 1 := by rw [exp_lt_one_iff]; linarith
      linarith
    have h2 : 1 + exp (-x) ≠ 0 := by positivity
    have h3 : 1 - exp (-(2 * x)) = (1 - exp (-x)) * (1 + exp (-x)) := by
      rw [show -(2 * x) = -x + -x by ring, exp_add]; ring
    simp only [h3, log_mul h1 h2]
    ring
  rw [key, integral_sub i1 (i2.const_mul _), integral_const_mul, hB, hs]
  ring

end StringTheory.Thermal
