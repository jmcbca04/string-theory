import StringTheory.StefanBoltzmann

/-!
# The bag-model deconfinement temperature of the quark–gluon plasma

## Physics background

Hot enough nuclear matter turns into a plasma of free quarks and gluons. The simplest
estimate of when this happens is the MIT bag model with two massless quark flavours at zero
baryon density. It compares two phases and picks the one with the higher pressure:

* **plasma**: 16 gluon states (2 spins × 8 colours) and 24 quark states (2 spins × 2 for
  particle/antiparticle × 3 colours × 2 flavours), minus the bag constant `B`;
* **pion gas**: 3 massless states (`π⁺`, `π⁰`, `π⁻`).

Units are `ħ = c = k_B = 1`.

## Results

* `plasmaPressure_eq`: `P = 37 π²T⁴/90 - B`, with `37 = 16 + 7/8 · 24`.
* `plasma_favoured_iff`, `pion_favoured_iff`, `coexistence_iff`: there is exactly one
  transition temperature, `T_c = (90B/(34π²))^{1/4}`, with the pion gas below it and the
  plasma above it.
* `plasma_thermodynamic`, `pion_thermodynamic`: `ε = T dP/dT - P`, so the energy densities
  used (with `+B` for the plasma) are the ones thermodynamics requires.
* `latent_heat`: the energy density jumps by exactly `4B` at `T_c`.
* `criticalTemperature_linear`: `T_c` is proportional to `B^{1/4}`.
* `criticalTemperature_200`, `criticalTemperature_215`: `B^{1/4} = 200 MeV` gives
  `143 < T_c < 144` MeV, and `215 MeV` gives `154 < T_c < 155` MeV.

## What is and isn't verified

Verified: everything from the momentum integrals to the statements above.

Taken as input: the bag model itself. `B` is a fitted parameter, so this does **not** predict
the transition temperature from first principles. Interactions and particle masses are
ignored. The model gives a first-order transition, whereas lattice QCD finds a smooth
crossover near 155 MeV at zero baryon density.
-/

open Real Set Filter Topology

namespace StringTheory.Deconfinement

open Thermal

/-- Gluon states: 2 spins × 8 colours. -/
def gluonStates : ℝ := 2 * 8
/-- Quark states: 2 spins × particle/antiparticle × 3 colours × 2 flavours. -/
def quarkStates : ℝ := 2 * 2 * 3 * 2
/-- Pion states: `π⁺`, `π⁰`, `π⁻`. -/
def pionStates : ℝ := 3

/-- Pressure of the quark–gluon plasma with bag constant `B`. -/
noncomputable def plasmaPressure (B T : ℝ) : ℝ :=
  gluonStates * bosePressure 1 T + quarkStates * fermiPressure 1 T - B

/-- Energy density of the quark–gluon plasma with bag constant `B`. -/
noncomputable def plasmaEnergy (B T : ℝ) : ℝ :=
  gluonStates * boseEnergy 1 T + quarkStates * fermiEnergy 1 T + B

/-- Pressure of a gas of massless pions. -/
noncomputable def pionPressure (T : ℝ) : ℝ := pionStates * bosePressure 1 T

/-- Energy density of a gas of massless pions. -/
noncomputable def pionEnergy (T : ℝ) : ℝ := pionStates * boseEnergy 1 T

theorem plasmaPressure_eq (B : ℝ) {T : ℝ} (hT : 0 < T) :
    plasmaPressure B T = 37 * π ^ 2 / 90 * T ^ 4 - B := by
  unfold plasmaPressure gluonStates quarkStates
  rw [bosePressure_eq one_pos hT, fermiPressure_eq one_pos hT]; ring

theorem plasmaEnergy_eq (B : ℝ) {T : ℝ} (hT : 0 < T) :
    plasmaEnergy B T = 37 * π ^ 2 / 30 * T ^ 4 + B := by
  unfold plasmaEnergy gluonStates quarkStates
  rw [boseEnergy_eq one_pos hT, fermiEnergy_eq one_pos hT]; ring

theorem pionPressure_eq {T : ℝ} (hT : 0 < T) : pionPressure T = 3 * π ^ 2 / 90 * T ^ 4 := by
  unfold pionPressure pionStates
  rw [bosePressure_eq one_pos hT]; ring

theorem pionEnergy_eq {T : ℝ} (hT : 0 < T) : pionEnergy T = 3 * π ^ 2 / 30 * T ^ 4 := by
  unfold pionEnergy pionStates
  rw [boseEnergy_eq one_pos hT]; ring

/-! ### Thermodynamic consistency -/

theorem thermodynamic_aux {P : ℝ → ℝ} {a b T : ℝ} (hT : 0 < T)
    (hP : ∀ t, 0 < t → P t = a * t ^ 4 - b) : T * deriv P T - P T = 3 * a * T ^ 4 + b := by
  have he : P =ᶠ[𝓝 T] fun t => a * t ^ 4 - b :=
    (eventually_gt_nhds hT).mono fun t ht => hP t ht
  have hd : HasDerivAt (fun t : ℝ => a * t ^ 4 - b) (a * (4 * T ^ 3)) T := by
    simpa using ((hasDerivAt_pow 4 T).const_mul a).sub_const b
  rw [he.deriv_eq, hd.deriv, hP T hT]; ring

/-- `ε = T dP/dT - P` for the plasma. In particular `-B` in the pressure forces `+B` in the
energy density. -/
theorem plasma_thermodynamic (B : ℝ) {T : ℝ} (hT : 0 < T) :
    plasmaEnergy B T = T * deriv (plasmaPressure B) T - plasmaPressure B T := by
  rw [thermodynamic_aux hT fun t ht => plasmaPressure_eq B ht, plasmaEnergy_eq B hT]; ring

/-- `ε = T dP/dT - P` for the pion gas. -/
theorem pion_thermodynamic {T : ℝ} (hT : 0 < T) :
    pionEnergy T = T * deriv pionPressure T - pionPressure T := by
  rw [thermodynamic_aux (b := 0) hT fun t ht => by rw [pionPressure_eq ht, sub_zero],
    pionEnergy_eq hT]
  ring

/-! ### The transition temperature -/

/-- `T_c = (90B/(34π²))^{1/4}`. -/
noncomputable def criticalTemperature (B : ℝ) : ℝ := (90 * B / (34 * π ^ 2)) ^ (1 / 4 : ℝ)

theorem criticalTemperature_pos {B : ℝ} (hB : 0 < B) : 0 < criticalTemperature B := by
  unfold criticalTemperature; positivity

theorem criticalTemperature_pow {B : ℝ} (hB : 0 ≤ B) :
    criticalTemperature B ^ 4 = 90 * B / (34 * π ^ 2) := by
  unfold criticalTemperature
  rw [← rpow_natCast, ← rpow_mul (by positivity)]
  norm_num

theorem pressure_difference {B T : ℝ} (hB : 0 ≤ B) (hT : 0 < T) :
    plasmaPressure B T - pionPressure T
      = 34 * π ^ 2 / 90 * (T ^ 4 - criticalTemperature B ^ 4) := by
  rw [plasmaPressure_eq B hT, pionPressure_eq hT, criticalTemperature_pow hB]
  field_simp
  ring

/-- The plasma has the higher pressure exactly above `T_c`. -/
theorem plasma_favoured_iff {B T : ℝ} (hB : 0 < B) (hT : 0 < T) :
    pionPressure T < plasmaPressure B T ↔ criticalTemperature B < T := by
  rw [← sub_pos, pressure_difference hB.le hT, mul_pos_iff_of_pos_left (by positivity), sub_pos,
    pow_lt_pow_iff_left₀ (criticalTemperature_pos hB).le hT.le (by norm_num)]

/-- The pion gas has the higher pressure exactly below `T_c`. -/
theorem pion_favoured_iff {B T : ℝ} (hB : 0 < B) (hT : 0 < T) :
    plasmaPressure B T < pionPressure T ↔ T < criticalTemperature B := by
  rw [← pow_lt_pow_iff_left₀ hT.le (criticalTemperature_pos hB).le (by norm_num : 4 ≠ 0),
    ← sub_neg, pressure_difference hB.le hT, ← sub_neg (a := T ^ 4)]
  rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left (by positivity), neg_pos]

/-- The two phases have equal pressure at `T_c` and at no other temperature. -/
theorem coexistence_iff {B T : ℝ} (hB : 0 < B) (hT : 0 < T) :
    plasmaPressure B T = pionPressure T ↔ T = criticalTemperature B := by
  have h1 := plasma_favoured_iff hB hT
  have h2 := pion_favoured_iff hB hT
  constructor
  · intro h
    exact le_antisymm (not_lt.1 fun h' => (h1.2 h').ne' h) (not_lt.1 fun h' => (h2.2 h').ne h)
  · intro h
    exact le_antisymm (not_lt.1 fun h' => (h1.1 h').ne' h) (not_lt.1 fun h' => (h2.1 h').ne h)

/-- At the transition the energy density jumps by exactly `4B`. -/
theorem latent_heat {B : ℝ} (hB : 0 < B) :
    plasmaEnergy B (criticalTemperature B) - pionEnergy (criticalTemperature B) = 4 * B := by
  have hT := criticalTemperature_pos hB
  rw [plasmaEnergy_eq B hT, pionEnergy_eq hT, criticalTemperature_pow hB.le]
  field_simp
  ring

/-! ### Numbers -/

/-- `T_c` is proportional to `B^{1/4}`: here `B = b⁴`. -/
theorem criticalTemperature_linear {b : ℝ} (hb : 0 ≤ b) :
    criticalTemperature (b ^ 4) = criticalTemperature 1 * b := by
  refine (pow_left_inj₀ ?_ ?_ (by norm_num : 4 ≠ 0)).1 ?_
  · unfold criticalTemperature; positivity
  · unfold criticalTemperature; positivity
  · rw [mul_pow, criticalTemperature_pow (by positivity), criticalTemperature_pow zero_le_one]
    ring

theorem criticalTemperature_mem {B lo hi : ℝ} (hB : 0 < B) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h1 : lo ^ 4 * (34 * 3.15 ^ 2) < 90 * B) (h2 : 90 * B < hi ^ 4 * (34 * 3.14 ^ 2)) :
    criticalTemperature B ∈ Ioo lo hi := by
  have hT := (criticalTemperature_pos hB).le
  have p1 : π ^ 2 < 3.15 ^ 2 := by gcongr; exact pi_lt_d2
  have p2 : 3.14 ^ 2 < π ^ 2 := by gcongr; exact pi_gt_d2
  constructor
  · rw [← pow_lt_pow_iff_left₀ hlo hT (by norm_num : 4 ≠ 0), criticalTemperature_pow hB.le,
      lt_div_iff₀ (by positivity)]
    exact lt_of_le_of_lt (by gcongr) h1
  · rw [← pow_lt_pow_iff_left₀ hT hhi (by norm_num : 4 ≠ 0), criticalTemperature_pow hB.le,
      div_lt_iff₀ (by positivity)]
    exact lt_of_lt_of_le h2 (by gcongr)

/-- `B^{1/4} = 200 MeV` gives a transition temperature between 143 and 144 MeV. -/
theorem criticalTemperature_200 : criticalTemperature (200 ^ 4) ∈ Ioo (143 : ℝ) 144 :=
  criticalTemperature_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `B^{1/4} = 215 MeV` gives a transition temperature between 154 and 155 MeV. -/
theorem criticalTemperature_215 : criticalTemperature (215 ^ 4) ∈ Ioo (154 : ℝ) 155 :=
  criticalTemperature_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end StringTheory.Deconfinement
