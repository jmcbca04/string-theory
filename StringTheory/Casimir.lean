import Mathlib
import StringTheory.CutoffLimits
import StringTheory.CriticalDimension
import StringTheory.Radial

/-!
# The Casimir effect from a physical cutoff (no zeta-function assumption)

## Physics background

Quantum fields have zero-point energy `½ħω` in every mode. Two parallel,
perfectly conducting plates a distance `a` apart restrict which modes fit
between them. The total zero-point energy is infinite both with and without
the plates, but the *difference* depends on `a`, and that produces a force.

Instead of declaring a divergent sum equal to a zeta value, here we do what a
careful physicist does:

1. Damp high-frequency modes with a cutoff `e^{-εκ}` (`κ` = wavenumber). Real
   metals become transparent at high frequency, so this is physically sensible.
   With the cutoff every sum and integral converges, and we compute them.
2. Subtract the energy that the same region holds without plates (the "bulk"
   energy: same density of modes, but continuous instead of discrete).
3. Prove that as `ε → 0⁺` the difference converges, and compute the limit.

## Results

* `cutoff_sum_tendsto_zeta`: `Σ n e^{-tn} - 1/t² → ζ(-1) = -1/12`. The divergent
  part is a pure pole `1/t²`, and what remains is the zeta value. This justifies
  the regularization assumed in `StringTheory.CriticalDimension`.
* `casimir_1d`: a field on an interval of length `a` (Dirichlet modes `nπ/a`)
  has Casimir energy `-πħc/(24a)`.
* `casimir_3d`: the electromagnetic field between parallel plates has Casimir
  energy per unit area `-π²ħc/(720 a³)`, the textbook result.
* `casimir_pressure`, `casimir_attractive`, `casimir_scaling`: the force per
  area is `-π²ħc/(240 a⁴)`: attractive, and 16× stronger at half the distance.

## What is and isn't verified

Verified by Lean: every sum, integral and limit. In particular that the
cutoff-dependent divergences (`a/ε⁴`-type terms) cancel exactly against the
bulk energy, and that the finite remainder is `-π²ħc/(720 a³)`.

Taken as input (physics, encoded in the definitions):
* the mode spectrum between perfect conductors: normal wavenumbers `nπ/a`, with
  two polarizations for `n ≥ 1` and one for `n = 0`;
* the transverse density of states `d²k/(2π)²` (the integral over `k ∈ ℝ²` is a
  genuine 2D integral; the reduction to polar coordinates is proved in
  `transverseEnergy_radial`);
* the bulk comparison energy: the mode sum over `n` replaced by `(a/π) ∫ dq`;
* the exponential form of the cutoff. Physically the result is known not to
  depend on the cutoff's shape, but we prove it only for this one.
-/

open Real Filter Topology MeasureTheory Set Asymptotics

namespace StringTheory.Casimir

/-! ### Calculus helpers -/

theorem tendsto_pow_mul_exp_neg_mul (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun q : ℝ => q ^ n * exp (-ε * q)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.const_mul_atTop hε)).div_const (ε ^ n)
  rw [zero_div] at h
  refine h.congr fun q => ?_
  simp only [Function.comp_apply, id, mul_pow, neg_mul]
  field_simp

/-- `ε * h → 0⁺` as `ε → 0⁺`, for fixed `h > 0`. -/
theorem tendsto_mul_const_nhdsGT {h : ℝ} (hh : 0 < h) :
    Tendsto (fun ε : ℝ => ε * h) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun ε : ℝ => ε * h) (𝓝 0) (𝓝 (0 * h)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact mul_pos hε hh

theorem exp_neg_mul_nat (y : ℝ) (n : ℕ) : exp (-y * n) = exp (-y) ^ n := by
  rw [← Real.exp_nsmul, nsmul_eq_mul, mul_comm]

/-! ### The cutoff sum and `ζ(-1)` -/

theorem tsum_nat_mul_exp_neg {t : ℝ} (ht : 0 < t) :
    ∑' n : ℕ, n * exp (-t * n) = exp (-t) / (1 - exp (-t)) ^ 2 := by
  have hx : ‖exp (-t)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact Cutoff.exp_neg_lt_one ht
  simp_rw [exp_neg_mul_nat]
  exact tsum_coe_mul_geometric_of_norm_lt_one hx

/-- **The cutoff sum converges to `ζ(-1)`.** `Σ n e^{-tn}` diverges like `1/t²` as
`t → 0⁺`; after removing that pole the limit is exactly `ζ(-1) = -1/12`. -/
theorem cutoff_sum_tendsto_zeta :
    Tendsto (fun t : ℝ => ∑' n : ℕ, n * exp (-t * n) - 1 / t ^ 2) (𝓝[>] 0)
      (𝓝 (riemannZeta (-1)).re) := by
  rw [riemannZeta_neg_one]
  have : ((-1 / 12 : ℂ)).re = -1 / 12 := by norm_num
  rw [this]
  refine Cutoff.tendsto_cutoff_1d.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [tsum_nat_mul_exp_neg ht]

/-! ### One dimension -/

section OneD

variable (ħ c a : ℝ)

/-- Cutoff zero-point energy of a field on an interval of length `a` with
Dirichlet modes `κₙ = nπ/a`, `n ≥ 1`. -/
noncomputable def energy1D (ε : ℝ) : ℝ :=
  ∑' n : ℕ, (1 / 2) * ħ * c * ((n + 1 : ℝ) * π / a) * exp (-ε * ((n + 1 : ℝ) * π / a))

/-- Cutoff zero-point energy of the same length of free space: the sum over modes
replaced by `(a/π) ∫ dκ`. -/
noncomputable def bulk1D (ε : ℝ) : ℝ :=
  (a / π) * ∫ κ in Ioi 0, (1 / 2) * ħ * c * κ * exp (-ε * κ)

variable {ħ c a}

/-- `∫₀^∞ C q e^{-εq} dq = C/ε²`, via the antiderivative `-C e^{-εq}(q/ε + 1/ε²)`. -/
theorem integral_mul_exp_neg {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∫ κ in Ioi 0, C * κ * exp (-ε * κ) = C / ε ^ 2 := by
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt
      (fun q => -C * exp (-ε * q) * (q / ε + 1 / ε ^ 2)) (C * x * exp (-ε * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun q => exp (-ε * q)) (exp (-ε * x) * (-ε)) x := by
      simpa using ((hasDerivAt_id x).const_mul (-ε)).exp
    have h2 : HasDerivAt (fun q => q / ε + 1 / ε ^ 2) (1 / ε) x := by
      simpa using ((hasDerivAt_id x).div_const ε).add_const (1 / ε ^ 2)
    convert (h1.const_mul (-C)).mul h2 using 1
    field_simp
    ring
  have hlim : Tendsto (fun q => -C * exp (-ε * q) * (q / ε + 1 / ε ^ 2)) atTop (𝓝 0) := by
    have := (((tendsto_pow_mul_exp_neg_mul 1 hε).div_const ε).add
      ((tendsto_pow_mul_exp_neg_mul 0 hε).div_const (ε ^ 2))).const_mul (-C)
    simp only [zero_div, add_zero, mul_zero] at this
    refine this.congr fun q => ?_
    ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun x hx => by have : (0 : ℝ) < x := hx; positivity) hlim]
  simp [div_eq_mul_inv]

theorem bulk1D_eq (hħ : 0 < ħ) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    bulk1D ħ c a ε = (a / π) * (ħ * c / 2 / ε ^ 2) := by
  unfold bulk1D
  rw [integral_mul_exp_neg (by positivity) hε]
  ring

theorem energy1D_eq (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    energy1D ħ c a ε =
      ħ * c * (π / a) / 2 * (exp (-(ε * (π / a))) / (1 - exp (-(ε * (π / a)))) ^ 2) := by
  set h := π / a with hh
  have hpos : 0 < ε * h := mul_pos hε (by positivity)
  have hx : ‖exp (-(ε * h))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact Cutoff.exp_neg_lt_one hpos
  have hS := (hasSum_coe_mul_geometric_of_norm_lt_one hx).mul_left (ħ * c * h / 2)
  have hS' := (hasSum_nat_add_iff' 1).mpr hS
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, mul_zero,
    sub_zero] at hS'
  unfold energy1D
  rw [← hS'.tsum_eq]
  congr 1
  · funext n
    rw [← exp_neg_mul_nat]
    push_cast
    rw [hh]
    ring_nf

/-- **1D Casimir effect.** With the exponential cutoff removed (`ε → 0⁺`), the
plate energy minus the bulk energy converges to `-πħc/(24a)`. -/
theorem casimir_1d (hħ : 0 < ħ) (hc : 0 < c) (ha : 0 < a) :
    Tendsto (fun ε => energy1D ħ c a ε - bulk1D ħ c a ε) (𝓝[>] 0)
      (𝓝 (-π * ħ * c / (24 * a))) := by
  have hh : 0 < π / a := by positivity
  have hlim := (Cutoff.tendsto_cutoff_1d.comp (tendsto_mul_const_nhdsGT hh)).const_mul
    (ħ * c * (π / a) / 2)
  have hval : ħ * c * (π / a) / 2 * (-1 / 12) = -π * ħ * c / (24 * a) := by
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Function.comp_apply, energy1D_eq ha hε, bulk1D_eq hħ hc hε]
  field_simp

end OneD

/-! ### Three dimensions: parallel plates -/

section ThreeD

variable (ħ c a : ℝ)

/-- Zero-point energy per unit plate area of one polarization of the modes with
normal wavenumber `q`: an integral over transverse wavevectors `k ∈ ℝ²` with
density `d²k/(2π)²`, each mode having wavenumber `κ = √(|k|² + q²)` and energy
`½ħcκ`, damped by `e^{-εκ}`. -/
noncomputable def transverseEnergy (ε q : ℝ) : ℝ :=
  ∫ k : EuclideanSpace ℝ (Fin 2),
    1 / (2 * π) ^ 2 * ((1 / 2) * ħ * c * √(‖k‖ ^ 2 + q ^ 2) * exp (-ε * √(‖k‖ ^ 2 + q ^ 2)))

/-- **Polar coordinates:** the 2D transverse integral in radial form,
`d²k/(2π)² → k dk/(2π)`. -/
theorem transverseEnergy_radial (ε q : ℝ) :
    transverseEnergy ħ c ε q = ∫ k in Ioi 0,
      k / (2 * π) * ((1 / 2) * ħ * c * √(k ^ 2 + q ^ 2) * exp (-ε * √(k ^ 2 + q ^ 2))) := by
  unfold transverseEnergy
  rw [integral_radial_fin_two (fun r => 1 / (2 * π) ^ 2 *
    ((1 / 2) * ħ * c * √(r ^ 2 + q ^ 2) * exp (-ε * √(r ^ 2 + q ^ 2)))),
    ← integral_const_mul]
  congr 1
  funext r
  field_simp

/-- Cutoff zero-point energy per unit area between perfectly conducting plates a
distance `a` apart: normal wavenumbers `nπ/a`, one polarization for `n = 0` and
two for `n ≥ 1`. -/
noncomputable def energy3D (ε : ℝ) : ℝ :=
  transverseEnergy ħ c ε 0 + ∑' n : ℕ, 2 * transverseEnergy ħ c ε ((n + 1 : ℝ) * π / a)

/-- Cutoff zero-point energy per unit area of a slab of free space of thickness `a`:
the sum over normal modes replaced by `(a/π) ∫ dq`, two polarizations. -/
noncomputable def bulk3D (ε : ℝ) : ℝ :=
  (a / π) * ∫ q in Ioi 0, 2 * transverseEnergy ħ c ε q

/-- Closed form of the transverse integral (up to the factor `ħc/4π`). -/
noncomputable def F (ε q : ℝ) : ℝ := exp (-ε * q) * (q ^ 2 / ε + 2 * q / ε ^ 2 + 2 / ε ^ 3)

variable {ħ c a}

/-- Antiderivative used for the transverse integral: `d/dω H(ω) = ω² e^{-εω}`. -/
noncomputable def H (ε ω : ℝ) : ℝ := -exp (-ε * ω) * (ω ^ 2 / ε + 2 * ω / ε ^ 2 + 2 / ε ^ 3)

theorem hasDerivAt_H {ε : ℝ} (hε : ε ≠ 0) (ω : ℝ) :
    HasDerivAt (H ε) (ω ^ 2 * exp (-ε * ω)) ω := by
  have h1 : HasDerivAt (fun q => exp (-ε * q)) (exp (-ε * ω) * (-ε)) ω := by
    simpa using ((hasDerivAt_id ω).const_mul (-ε)).exp
  have h2 : HasDerivAt (fun q => q ^ 2 / ε + 2 * q / ε ^ 2 + 2 / ε ^ 3)
      (2 * ω / ε + 2 / ε ^ 2) ω := by
    have := ((((hasDerivAt_pow 2 ω).div_const ε).add
      (((hasDerivAt_id ω).const_mul 2).div_const (ε ^ 2))).add_const (2 / ε ^ 3))
    convert this using 1
    all_goals first | (funext x; simp) | norm_num
  unfold H
  convert h1.neg.mul h2 using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem tendsto_H {ε : ℝ} (hε : 0 < ε) : Tendsto (H ε) atTop (𝓝 0) := by
  have := ((((tendsto_pow_mul_exp_neg_mul 2 hε).div_const ε).add
    (((tendsto_pow_mul_exp_neg_mul 1 hε).const_mul 2).div_const (ε ^ 2))).add
    (((tendsto_pow_mul_exp_neg_mul 0 hε)).const_mul (2 / ε ^ 3))).neg
  simp only [zero_div, mul_zero, add_zero, neg_zero] at this
  refine this.congr fun q => ?_
  unfold H
  ring

theorem transverseEnergy_eq (hħ : 0 < ħ) (hc : 0 < c) {ε q : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) :
    transverseEnergy ħ c ε q = ħ * c / (4 * π) * F ε q := by
  set C := ħ * c / (4 * π)
  have hκ : ∀ k : ℝ, 0 < k → 0 < √(k ^ 2 + q ^ 2) := fun k hk =>
    Real.sqrt_pos.mpr (by positivity)
  have hd : ∀ k ∈ Ioi (0 : ℝ), HasDerivAt (fun k => C * H ε √(k ^ 2 + q ^ 2))
      (k / (2 * π) * ((1 / 2) * ħ * c * √(k ^ 2 + q ^ 2) * exp (-ε * √(k ^ 2 + q ^ 2)))) k := by
    intro k (hk : 0 < k)
    have hs : HasDerivAt (fun k => √(k ^ 2 + q ^ 2)) (k / √(k ^ 2 + q ^ 2)) k := by
      have := ((hasDerivAt_pow 2 k).add_const (q ^ 2)).sqrt (by positivity)
      convert this using 1
      field_simp
      ring
    have := ((hasDerivAt_H hε.ne' _).comp k hs).const_mul C
    convert this using 1
    · rfl
    · have hne := (hκ k hk).ne'
      simp only [C]
      field_simp
      ring
  have hcont : ContinuousWithinAt (fun k => C * H ε √(k ^ 2 + q ^ 2)) (Ici 0) 0 := by
    apply Continuous.continuousWithinAt
    unfold H
    fun_prop
  have hlim : Tendsto (fun k => C * H ε √(k ^ 2 + q ^ 2)) atTop (𝓝 0) := by
    have hs : Tendsto (fun k : ℝ => √(k ^ 2 + q ^ 2)) atTop atTop := by
      refine tendsto_atTop_mono (fun k => ?_) tendsto_id
      calc k ≤ |k| := le_abs_self k
        _ = √(k ^ 2) := (Real.sqrt_sq_eq_abs k).symm
        _ ≤ √(k ^ 2 + q ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    simpa using ((tendsto_H hε).comp hs).const_mul C
  have hpos : ∀ k ∈ Ioi (0 : ℝ),
      0 ≤ k / (2 * π) * ((1 / 2) * ħ * c * √(k ^ 2 + q ^ 2) * exp (-ε * √(k ^ 2 + q ^ 2))) := by
    intro k (hk : 0 < k)
    positivity
  rw [transverseEnergy_radial]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hd hpos hlim]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    Real.sqrt_sq hq, F, H]
  ring

theorem hasSum_F {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    HasSum (fun m : ℕ => F ε (m * h))
      (h ^ 2 / ε * (exp (-(ε * h)) * (1 + exp (-(ε * h))) / (1 - exp (-(ε * h))) ^ 3)
        + 2 * h / ε ^ 2 * (exp (-(ε * h)) / (1 - exp (-(ε * h))) ^ 2)
        + 2 / ε ^ 3 * (1 - exp (-(ε * h)))⁻¹) := by
  have hlt : exp (-(ε * h)) < 1 := Cutoff.exp_neg_lt_one (mul_pos hε hh)
  have hx : ‖exp (-(ε * h))‖ < 1 := by
    rwa [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  have h2 := (hasSum_sq_mul_geometric_of_norm_lt_one hx).mul_left (h ^ 2 / ε)
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hx).mul_left (2 * h / ε ^ 2)
  have h0 := (hasSum_geometric_of_lt_one (exp_pos _).le hlt).mul_left (2 / ε ^ 3)
  convert (h2.add h1).add h0 using 1
  funext m
  unfold F
  rw [show -ε * (m * h) = -(ε * h) * m by ring, exp_neg_mul_nat]
  ring

theorem energy3D_eq (hħ : 0 < ħ) (hc : 0 < c) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    let h := π / a
    let x := exp (-(ε * h))
    energy3D ħ c a ε = ħ * c / (4 * π) * (2 * (h ^ 2 / ε * (x * (1 + x) / (1 - x) ^ 3)
        + 2 * h / ε ^ 2 * (x / (1 - x) ^ 2) + 2 / ε ^ 3 * (1 - x)⁻¹) - 2 / ε ^ 3) := by
  intro h x
  have hh : 0 < h := by positivity
  have hS := (hasSum_F hε hh).mul_left (2 * (ħ * c / (4 * π)))
  have hS' := (hasSum_nat_add_iff' 1).mpr hS
  unfold energy3D
  rw [transverseEnergy_eq hħ hc hε le_rfl]
  have hsum : ∑' n : ℕ, 2 * transverseEnergy ħ c ε ((n + 1 : ℝ) * π / a) =
      ∑' n : ℕ, 2 * (ħ * c / (4 * π)) * F ε (((n + 1 : ℕ) : ℝ) * h) := by
    congr 1
    funext n
    rw [transverseEnergy_eq hħ hc hε (by positivity)]
    push_cast
    simp only [h]
    ring_nf
  rw [hsum, hS'.tsum_eq]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, F, x]
  simp
  ring

theorem bulk3D_eq (hħ : 0 < ħ) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    bulk3D ħ c a ε = (a / π) * (ħ * c / (2 * π) * (6 / ε ^ 4)) := by
  unfold bulk3D
  congr 1
  set C := ħ * c / (2 * π)
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun q => C * F ε q)
    (by
      intro q hq
      have hq' : 0 < q := hq
      simp only
      rw [transverseEnergy_eq hħ hc hε hq'.le]
      simp only [C]
      ring)]
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt
      (fun q => -C * exp (-ε * q) * (q ^ 2 / ε ^ 2 + 4 * q / ε ^ 3 + 6 / ε ^ 4))
      (C * F ε x) x := by
    intro x _
    have h1 : HasDerivAt (fun q => exp (-ε * q)) (exp (-ε * x) * (-ε)) x := by
      simpa using ((hasDerivAt_id x).const_mul (-ε)).exp
    have h2 : HasDerivAt (fun q => q ^ 2 / ε ^ 2 + 4 * q / ε ^ 3 + 6 / ε ^ 4)
        (2 * x / ε ^ 2 + 4 / ε ^ 3) x := by
      have := ((((hasDerivAt_pow 2 x).div_const (ε ^ 2)).add
        (((hasDerivAt_id x).const_mul 4).div_const (ε ^ 3))).add_const (6 / ε ^ 4))
      convert this using 1
      all_goals first | (funext x; simp) | norm_num
    convert (h1.const_mul (-C)).mul h2 using 1
    unfold F
    field_simp
    ring
  have hlim : Tendsto (fun q => -C * exp (-ε * q) * (q ^ 2 / ε ^ 2 + 4 * q / ε ^ 3 + 6 / ε ^ 4))
      atTop (𝓝 0) := by
    have := ((((tendsto_pow_mul_exp_neg_mul 2 hε).div_const (ε ^ 2)).add
      (((tendsto_pow_mul_exp_neg_mul 1 hε).const_mul 4).div_const (ε ^ 3))).add
      (((tendsto_pow_mul_exp_neg_mul 0 hε)).const_mul (6 / ε ^ 4))).const_mul (-C)
    simp only [zero_div, mul_zero, add_zero] at this
    refine this.congr fun q => ?_
    ring
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ C * F ε x := by
    intro x (hx : 0 < x)
    unfold F
    positivity
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim]
  simp

/-- **Casimir effect for parallel plates.** As the cutoff is removed (`ε → 0⁺`),
the zero-point energy per unit area between the plates minus that of the same
slab of free space converges to `-π²ħc/(720 a³)`. -/
theorem casimir_3d (hħ : 0 < ħ) (hc : 0 < c) (ha : 0 < a) :
    Tendsto (fun ε => energy3D ħ c a ε - bulk3D ħ c a ε) (𝓝[>] 0)
      (𝓝 (-π ^ 2 * ħ * c / (720 * a ^ 3))) := by
  have hh : 0 < π / a := by positivity
  have hlim := (Cutoff.tendsto_cutoff_3d.comp (tendsto_mul_const_nhdsGT hh)).const_mul
    (ħ * c * (π / a) ^ 3 / (2 * π))
  have hval : ħ * c * (π / a) ^ 3 / (2 * π) * (-1 / 360) = -π ^ 2 * ħ * c / (720 * a ^ 3) := by
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hx1 : 1 - exp (-(ε * (π / a))) ≠ 0 :=
    (sub_pos.mpr (Cutoff.exp_neg_lt_one (mul_pos hε hh))).ne'
  rw [Function.comp_apply, energy3D_eq hħ hc ha hε, bulk3D_eq hħ hc hε]
  simp only [Cutoff.G3]
  have hε0 : ε ≠ 0 := hε.ne'
  have ha0 : a ≠ 0 := ha.ne'
  generalize exp (-(ε * (π / a))) = x at hx1 ⊢
  field_simp
  ring

/-! ### Force between the plates -/

variable (ħ c)

/-- The Casimir energy per unit area at plate separation `a`. -/
noncomputable def casimirEnergy (a : ℝ) : ℝ := -π ^ 2 * ħ * c / (720 * a ^ 3)

/-- The Casimir pressure: minus the derivative of the energy per area with respect
to the separation. Negative means attractive. -/
noncomputable def casimirPressure (a : ℝ) : ℝ := -deriv (casimirEnergy ħ c) a

variable {ħ c}

theorem hasDerivAt_casimirEnergy (ha : a ≠ 0) :
    HasDerivAt (casimirEnergy ħ c) (π ^ 2 * ħ * c / (240 * a ^ 4)) a := by
  have := ((hasDerivAt_pow 3 a).inv (pow_ne_zero 3 ha)).const_mul (-π ^ 2 * ħ * c / 720)
  convert this using 1
  · funext b
    unfold casimirEnergy
    simp only [Pi.inv_apply]
    ring
  · field_simp
    ring

/-- **Casimir pressure:** `P = -π²ħc/(240 a⁴)`. -/
theorem casimir_pressure (ha : a ≠ 0) :
    casimirPressure ħ c a = -π ^ 2 * ħ * c / (240 * a ^ 4) := by
  unfold casimirPressure
  rw [(hasDerivAt_casimirEnergy ha).deriv]
  ring

/-- The force is attractive. -/
theorem casimir_attractive (hħ : 0 < ħ) (hc : 0 < c) (ha : 0 < a) :
    casimirPressure ħ c a < 0 := by
  rw [casimir_pressure ha.ne']
  have : 0 < π ^ 2 * ħ * c / (240 * a ^ 4) := by positivity
  linarith [show -π ^ 2 * ħ * c / (240 * a ^ 4) = -(π ^ 2 * ħ * c / (240 * a ^ 4)) by ring]

/-- Halving the gap multiplies the force by 16 (the `1/a⁴` law). -/
theorem casimir_scaling (ha : a ≠ 0) :
    casimirPressure ħ c (a / 2) = 16 * casimirPressure ħ c a := by
  rw [casimir_pressure ha, casimir_pressure (div_ne_zero ha two_ne_zero)]
  field_simp
  ring

end ThreeD

end StringTheory.Casimir
