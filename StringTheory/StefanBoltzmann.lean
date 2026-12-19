import StringTheory.Radial
import StringTheory.ThermalIntegrals

/-!
# Thermal gases of massless particles and the Stefan–Boltzmann law

## Setup

One spin state of a massless particle has energy `κ|k|` at wavevector `k ∈ ℝ³`, where
`κ = ħc`, and the density of states is `d³k/(2π)³`. At temperature `τ = k_B T` (in energy
units, zero chemical potential) statistical mechanics gives

* energy density: `∫ d³k/(2π)³ κ|k| / (e^{κ|k|/τ} ∓ 1)`,
* pressure (minus the free energy per volume): `∓τ ∫ d³k/(2π)³ log(1 ∓ e^{-κ|k|/τ})`,

with upper signs for bosons and lower signs for fermions.

## Results

* `boseEnergy_eq`, `bosePressure_eq`: `π²τ⁴/(30κ³)` and `π²τ⁴/(90κ³)`.
* `fermiEnergy_eq`, `fermiPressure_eq`: `7/8` of the bosonic values.
* `boseEnergy_eq_three_mul`, `fermiEnergy_eq_three_mul`: energy density `= 3 ×` pressure.
* `stefan_boltzmann`: a black body radiates `σT⁴` per unit area, `σ = π²k_B⁴/(60ħ³c²)`.
* `stefanBoltzmann_SI`: with the exact SI values of the constants, `σ` lies between
  `5.6703` and `5.6704` times `10⁻⁸ W m⁻² K⁻⁴`.

## What is assumed

The Bose–Einstein and Fermi–Dirac formulas above, two polarizations for the photon, and
that black-body radiation is isotropic and leaves the surface at speed `c` (so the outgoing
flux is the integral of `cos θ` over a hemisphere). Every integral is proved.
-/

open Real MeasureTheory Set

namespace StringTheory.Thermal

/-- Energy density of one bosonic state (`κ = ħc`, `τ = k_B T`). -/
noncomputable def boseEnergy (κ τ : ℝ) : ℝ :=
  ∫ k : EuclideanSpace ℝ (Fin 3), 1 / (2 * π) ^ 3 * (κ * ‖k‖ / (exp (κ * ‖k‖ / τ) - 1))

/-- Energy density of one fermionic state. -/
noncomputable def fermiEnergy (κ τ : ℝ) : ℝ :=
  ∫ k : EuclideanSpace ℝ (Fin 3), 1 / (2 * π) ^ 3 * (κ * ‖k‖ / (exp (κ * ‖k‖ / τ) + 1))

/-- Pressure of one bosonic state, from the grand-canonical free energy. -/
noncomputable def bosePressure (κ τ : ℝ) : ℝ :=
  ∫ k : EuclideanSpace ℝ (Fin 3), 1 / (2 * π) ^ 3 * (-τ * log (1 - exp (-(κ * ‖k‖ / τ))))

/-- Pressure of one fermionic state, from the grand-canonical free energy. -/
noncomputable def fermiPressure (κ τ : ℝ) : ℝ :=
  ∫ k : EuclideanSpace ℝ (Fin 3), 1 / (2 * π) ^ 3 * (τ * log (1 + exp (-(κ * ‖k‖ / τ))))

/-- Reduction of a thermal momentum integral to a one-dimensional one. -/
theorem integral_thermal {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) (G g : ℝ → ℝ)
    (hG : ∀ r, G r = τ * g (κ / τ * r)) :
    ∫ k : EuclideanSpace ℝ (Fin 3), 1 / (2 * π) ^ 3 * G ‖k‖
      = τ ^ 4 / (2 * π ^ 2 * κ ^ 3) * ∫ x in Ioi (0 : ℝ), x ^ 2 * g x := by
  have hs : 0 < κ / τ := by positivity
  have h := integral_comp_mul_left_Ioi (fun x : ℝ => x ^ 2 * g x) 0 hs
  rw [mul_zero, smul_eq_mul] at h
  rw [integral_radial_fin_three (fun r => 1 / (2 * π) ^ 3 * G r)]
  have : ∀ r : ℝ, r ^ 2 * (1 / (2 * π) ^ 3 * G r)
      = τ ^ 3 / ((2 * π) ^ 3 * κ ^ 2) * ((κ / τ * r) ^ 2 * g (κ / τ * r)) := fun r => by
    rw [hG]; field_simp
  simp only [this]
  rw [integral_const_mul, h]
  field_simp
  ring

theorem boseEnergy_eq {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) :
    boseEnergy κ τ = π ^ 2 * τ ^ 4 / (30 * κ ^ 3) := by
  unfold boseEnergy
  rw [integral_thermal hκ hτ (fun r => κ * r / (exp (κ * r / τ) - 1))
    (fun x => x / (exp x - 1)) (fun r => by rw [div_mul_eq_mul_div]; field_simp)]
  rw [show (fun x : ℝ => x ^ 2 * (x / (exp x - 1))) = fun x => x ^ 3 / (exp x - 1) by
    ext x; ring, integral_bose]
  field_simp
  ring

theorem fermiEnergy_eq {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) :
    fermiEnergy κ τ = 7 / 8 * (π ^ 2 * τ ^ 4 / (30 * κ ^ 3)) := by
  unfold fermiEnergy
  rw [integral_thermal hκ hτ (fun r => κ * r / (exp (κ * r / τ) + 1))
    (fun x => x / (exp x + 1)) (fun r => by rw [div_mul_eq_mul_div]; field_simp)]
  rw [show (fun x : ℝ => x ^ 2 * (x / (exp x + 1))) = fun x => x ^ 3 / (exp x + 1) by
    ext x; ring, integral_fermi]
  field_simp
  ring

theorem bosePressure_eq {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) :
    bosePressure κ τ = π ^ 2 * τ ^ 4 / (90 * κ ^ 3) := by
  unfold bosePressure
  rw [integral_thermal hκ hτ (fun r => -τ * log (1 - exp (-(κ * r / τ))))
    (fun x => -log (1 - exp (-x))) (fun r => by rw [div_mul_eq_mul_div]; ring),
    integral_bose_log]
  field_simp
  ring

theorem fermiPressure_eq {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) :
    fermiPressure κ τ = 7 / 8 * (π ^ 2 * τ ^ 4 / (90 * κ ^ 3)) := by
  unfold fermiPressure
  rw [integral_thermal hκ hτ (fun r => τ * log (1 + exp (-(κ * r / τ))))
    (fun x => log (1 + exp (-x))) (fun r => by rw [div_mul_eq_mul_div]),
    integral_fermi_log]
  field_simp
  ring

/-- For massless bosons the energy density is three times the pressure. -/
theorem boseEnergy_eq_three_mul {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) :
    boseEnergy κ τ = 3 * bosePressure κ τ := by
  rw [boseEnergy_eq hκ hτ, bosePressure_eq hκ hτ]; ring

/-- For massless fermions the energy density is three times the pressure. -/
theorem fermiEnergy_eq_three_mul {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) :
    fermiEnergy κ τ = 3 * fermiPressure κ τ := by
  rw [fermiEnergy_eq hκ hτ, fermiPressure_eq hκ hτ]; ring

/-! ### The Stefan–Boltzmann law -/

/-- Energy density of black-body radiation: photons have two polarizations. -/
noncomputable def photonEnergy (ħ c kB T : ℝ) : ℝ := 2 * boseEnergy (ħ * c) (kB * T)

/-- Power radiated per unit area: energy density `u`, spread evenly over all directions and
moving at speed `c`, crossing the surface at angle `θ` to its normal. -/
noncomputable def radiatedPower (ħ c kB T : ℝ) : ℝ :=
  ∫ _ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..(π / 2),
    photonEnergy ħ c kB T / (4 * π) * (c * cos θ) * sin θ

/-- The Stefan–Boltzmann constant `π²k_B⁴/(60ħ³c²)`. -/
noncomputable def stefanBoltzmannConstant (ħ c kB : ℝ) : ℝ :=
  π ^ 2 * kB ^ 4 / (60 * ħ ^ 3 * c ^ 2)

/-- **Stefan–Boltzmann law**: a black body radiates `σT⁴` per unit area. -/
theorem stefan_boltzmann {ħ c kB T : ℝ} (hħ : 0 < ħ) (hc : 0 < c) (hk : 0 < kB) (hT : 0 < T) :
    radiatedPower ħ c kB T = stefanBoltzmannConstant ħ c kB * T ^ 4 := by
  have hang : ∫ θ in (0 : ℝ)..(π / 2), sin θ * cos θ = 1 / 2 := by
    rw [integral_sin_mul_cos₁]; simp
  have hin : ∀ u : ℝ, ∫ θ in (0 : ℝ)..(π / 2), u / (4 * π) * (c * cos θ) * sin θ
      = u * c / (8 * π) := fun u => by
    rw [show (fun θ : ℝ => u / (4 * π) * (c * cos θ) * sin θ)
      = fun θ => u * c / (4 * π) * (sin θ * cos θ) by ext θ; ring,
      intervalIntegral.integral_const_mul, hang]
    ring
  unfold radiatedPower stefanBoltzmannConstant
  rw [hin, intervalIntegral.integral_const, smul_eq_mul, photonEnergy,
    boseEnergy_eq (mul_pos hħ hc) (mul_pos hk hT)]
  field_simp
  ring

/-- With the exact SI values of `h`, `c` and `k_B`, `σ ≈ 5.6704 × 10⁻⁸ W m⁻² K⁻⁴`. -/
theorem stefanBoltzmann_SI :
    stefanBoltzmannConstant (6.62607015e-34 / (2 * π)) 299792458 1.380649e-23
      ∈ Ioo (5.6703e-8 : ℝ) 5.6704e-8 := by
  have e : stefanBoltzmannConstant (6.62607015e-34 / (2 * π)) 299792458 1.380649e-23
      = π ^ 5 * (2 * 1.380649e-23 ^ 4 / (15 * 6.62607015e-34 ^ 3 * 299792458 ^ 2)) := by
    unfold stefanBoltzmannConstant
    field_simp
    norm_num
  have h1 : (3.141592 : ℝ) ^ 5 < π ^ 5 := by gcongr; exact pi_gt_d6
  have h2 : π ^ 5 < (3.141593 : ℝ) ^ 5 := by gcongr; exact pi_lt_d6
  rw [e]
  constructor
  · refine lt_trans ?_ (mul_lt_mul_of_pos_right h1 (by norm_num))
    norm_num
  · refine lt_trans (mul_lt_mul_of_pos_right h2 (by norm_num)) ?_
    norm_num

end StringTheory.Thermal
