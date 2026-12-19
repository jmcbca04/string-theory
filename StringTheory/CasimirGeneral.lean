import Mathlib
import StringTheory.EulerMaclaurin
import StringTheory.Radial

/-!
# Cutoff independence of the Casimir energy

`StringTheory.Casimir` proved the parallel-plate result `-π²ħc/(720 a³)` for the
exponential cutoff `e^{-εκ}`. Here we prove it for **any** cutoff function `χ`
that is smooth enough, decays fast enough, and satisfies `χ(0) = 1`: the mode with
wavenumber `κ` is weighted by `χ(εκ)`, and as `ε → 0⁺`

    E_plates(ε) - E_bulk(ε)  →  -π²ħc/(720 a³).

We prove more: an explicit error bound `|E_plates - E_bulk + π²ħc/(720a³)| ≤ K ε`.

The transverse momentum integral is a genuine integral over `ℝ²` (no
polar-coordinate assumption): see `StringTheory.integral_radial_fin_two`.

## Proof outline

1. Polar coordinates and the substitution `ω = √(k² + q²)` turn the transverse
   energy at normal wavenumber `q` into `(ħc/4π) f(q)`, `f(q) = ∫_q^∞ ω² χ(εω) dω`.
2. With `h = π/a` and `g(x) = f(xh)`, the plate energy minus the bulk energy is
   `(ħc/2π) (Σ_{n≥0} g(n) - g(0)/2 - ∫₀^∞ g)`.
3. Euler–Maclaurin (`StringTheory.EulerMaclaurin`) evaluates this as
   `-g'(0)/12 + g'''(0)/720 + R`. Here `g'(0) = 0` and `g'''(0) = -2h³ χ(0) = -2h³`,
   giving `-π²ħc/(720 a³)`, while `|R| ≤ ∫|g⁽⁵⁾| = O(ε)`.

The answer depends on the cutoff only through `χ(0) = 1`: that is cutoff
independence.

## Hypotheses on the cutoff (`CutoffFn`)

`χ` is four times differentiable with continuous fourth derivative (derivatives
passed explicitly as `χ₁, …, χ₄`), `χ(0) = 1`, and `χ` and its first four
derivatives are bounded by `C (1 + u)⁻⁸` for `u ≥ 0`. The exponential, Gaussian,
and smooth compactly supported cutoffs all qualify.
-/

open Real Filter Topology MeasureTheory Set

namespace StringTheory.CasimirGeneral

/-! ### An elementary integral -/

theorem tendsto_inv_one_add_pow {c : ℝ} (hc : 0 < c) (m : ℕ) (hm : m ≠ 0) :
    Tendsto (fun ω : ℝ => ((1 + c * ω) ^ m)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hm).comp
    (tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop hc)))

/-- `∫_q^∞ (1 + cω)^{-(k+2)} dω = (1 + cq)^{-(k+1)} / ((k+1)c)`, with integrability. -/
theorem integral_inv_one_add_pow {c q : ℝ} (hc : 0 < c) (hq : 0 ≤ q) (k : ℕ) :
    IntegrableOn (fun ω => ((1 + c * ω) ^ (k + 2))⁻¹) (Ioi q) ∧
      ∫ ω in Ioi q, ((1 + c * ω) ^ (k + 2))⁻¹ = ((1 + c * q) ^ (k + 1))⁻¹ / ((k + 1) * c) := by
  have hd : ∀ x ∈ Ici q, HasDerivAt (fun ω => -((1 + c * ω) ^ (k + 1))⁻¹ / ((k + 1) * c))
      (((1 + c * x) ^ (k + 2))⁻¹) x := by
    intro x hx
    have hx0 : 0 < 1 + c * x := by have : (0 : ℝ) ≤ x := le_trans hq hx; positivity
    have h1 : HasDerivAt (fun ω => 1 + c * ω) c x := by
      simpa using ((hasDerivAt_id x).const_mul c).const_add 1
    have h2 := ((h1.pow (k + 1)).inv (pow_ne_zero _ hx0.ne')).neg.div_const ((k + 1) * c)
    convert h2 using 1
    simp only [Pi.pow_apply, Nat.add_sub_cancel]
    field_simp
    push_cast
    ring
  have hpos : ∀ x ∈ Ioi q, 0 ≤ ((1 + c * x) ^ (k + 2))⁻¹ := by
    intro x hx
    have : (0 : ℝ) ≤ x := le_trans hq (le_of_lt hx)
    positivity
  have hlim : Tendsto (fun ω => -((1 + c * ω) ^ (k + 1))⁻¹ / ((k + 1) * c)) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_one_add_pow hc (k + 1) (by omega)).neg).div_const ((k + 1) * c)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim]
  ring

/-! ### Cutoff functions -/

/-- An admissible cutoff: `χ` with derivatives `χ₁ … χ₄`, `χ(0) = 1`, rapid decay. -/
structure CutoffFn where
  χ : ℝ → ℝ
  χ1 : ℝ → ℝ
  χ2 : ℝ → ℝ
  χ3 : ℝ → ℝ
  χ4 : ℝ → ℝ
  d0 : ∀ u, HasDerivAt χ (χ1 u) u
  d1 : ∀ u, HasDerivAt χ1 (χ2 u) u
  d2 : ∀ u, HasDerivAt χ2 (χ3 u) u
  d3 : ∀ u, HasDerivAt χ3 (χ4 u) u
  cont4 : Continuous χ4
  at_zero : χ 0 = 1
  C : ℝ
  b0 : ∀ u, 0 ≤ u → |χ u| ≤ C * ((1 + u) ^ 8)⁻¹
  b1 : ∀ u, 0 ≤ u → |χ1 u| ≤ C * ((1 + u) ^ 8)⁻¹
  b2 : ∀ u, 0 ≤ u → |χ2 u| ≤ C * ((1 + u) ^ 8)⁻¹
  b3 : ∀ u, 0 ≤ u → |χ3 u| ≤ C * ((1 + u) ^ 8)⁻¹
  b4 : ∀ u, 0 ≤ u → |χ4 u| ≤ C * ((1 + u) ^ 8)⁻¹

namespace CutoffFn

variable (K : CutoffFn)

theorem C_nonneg : 0 ≤ K.C := by
  have := K.b0 0 le_rfl
  rw [K.at_zero] at this
  norm_num at this
  linarith

theorem cont0 : Continuous K.χ := continuous_iff_continuousAt.2 fun u => (K.d0 u).continuousAt
theorem cont1 : Continuous K.χ1 := continuous_iff_continuousAt.2 fun u => (K.d1 u).continuousAt
theorem cont2 : Continuous K.χ2 := continuous_iff_continuousAt.2 fun u => (K.d2 u).continuousAt
theorem cont3 : Continuous K.χ3 := continuous_iff_continuousAt.2 fun u => (K.d3 u).continuousAt

/-- `ψ(u) = u² χ(u)` and its derivatives `ψ₁ … ψ₄`. -/
noncomputable def ψ0 (u : ℝ) : ℝ := u ^ 2 * K.χ u
noncomputable def ψ1 (u : ℝ) : ℝ := 2 * u * K.χ u + u ^ 2 * K.χ1 u
noncomputable def ψ2 (u : ℝ) : ℝ := 2 * K.χ u + 4 * u * K.χ1 u + u ^ 2 * K.χ2 u
noncomputable def ψ3 (u : ℝ) : ℝ := 6 * K.χ1 u + 6 * u * K.χ2 u + u ^ 2 * K.χ3 u
noncomputable def ψ4 (u : ℝ) : ℝ := 12 * K.χ2 u + 8 * u * K.χ3 u + u ^ 2 * K.χ4 u

theorem hasDerivAt_ψ0 (u : ℝ) : HasDerivAt K.ψ0 (K.ψ1 u) u := by
  have := (hasDerivAt_pow 2 u).mul (K.d0 u)
  unfold ψ0 ψ1
  convert this using 1
  simp

theorem hasDerivAt_ψ1 (u : ℝ) : HasDerivAt K.ψ1 (K.ψ2 u) u := by
  have := (((hasDerivAt_id u).const_mul 2).mul (K.d0 u)).add ((hasDerivAt_pow 2 u).mul (K.d1 u))
  unfold ψ1 ψ2
  convert this using 1
  · funext x; simp
  · simp; ring

theorem hasDerivAt_ψ2 (u : ℝ) : HasDerivAt K.ψ2 (K.ψ3 u) u := by
  have := (((K.d0 u).const_mul 2).add (((hasDerivAt_id u).const_mul 4).mul (K.d1 u))).add
    ((hasDerivAt_pow 2 u).mul (K.d2 u))
  unfold ψ2 ψ3
  convert this using 1
  · funext x; simp
  · simp; ring

theorem hasDerivAt_ψ3 (u : ℝ) : HasDerivAt K.ψ3 (K.ψ4 u) u := by
  have := (((K.d1 u).const_mul 6).add (((hasDerivAt_id u).const_mul 6).mul (K.d2 u))).add
    ((hasDerivAt_pow 2 u).mul (K.d3 u))
  unfold ψ3 ψ4
  convert this using 1
  · funext x; simp
  · simp; ring

theorem contψ0 : Continuous K.ψ0 := by unfold ψ0; have := K.cont0; fun_prop
theorem contψ1 : Continuous K.ψ1 := by unfold ψ1; have := K.cont0; have := K.cont1; fun_prop
theorem contψ2 : Continuous K.ψ2 := by
  unfold ψ2; have := K.cont0; have := K.cont1; have := K.cont2; fun_prop
theorem contψ3 : Continuous K.ψ3 := by
  unfold ψ3; have := K.cont1; have := K.cont2; have := K.cont3; fun_prop
theorem contψ4 : Continuous K.ψ4 := by
  unfold ψ4; have := K.cont2; have := K.cont3; have := K.cont4; fun_prop

theorem ψ0_zero : K.ψ0 0 = 0 := by simp [ψ0]
theorem ψ2_zero : K.ψ2 0 = 2 := by simp [ψ2, K.at_zero]

/-- A combination `p X + q u Y + r u² Z` of terms bounded by `B`. -/
theorem combo_le {u B X Y Z p q r : ℝ} (hu : 0 ≤ u) (hB : 0 ≤ B)
    (hX : |X| ≤ B) (hY : |Y| ≤ B) (hZ : |Z| ≤ B) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hpqr : p + q * u + r * u ^ 2 ≤ 12 * (1 + u) ^ 2) :
    |p * X + q * u * Y + r * u ^ 2 * Z| ≤ 12 * (1 + u) ^ 2 * B := by
  have hu2 : 0 ≤ u ^ 2 := by positivity
  calc |p * X + q * u * Y + r * u ^ 2 * Z|
      ≤ |p * X| + |q * u * Y| + |r * u ^ 2 * Z| := abs_add_three _ _ _
    _ = p * |X| + q * u * |Y| + r * u ^ 2 * |Z| := by
        simp only [abs_mul, abs_of_nonneg hp, abs_of_nonneg hq, abs_of_nonneg hu,
          abs_of_nonneg hr, abs_of_nonneg hu2]
    _ ≤ p * B + q * u * B + r * u ^ 2 * B := by gcongr
    _ = (p + q * u + r * u ^ 2) * B := by ring
    _ ≤ 12 * (1 + u) ^ 2 * B := by gcongr

theorem twelve_bound {u : ℝ} (hu : 0 ≤ u) (C : ℝ) :
    12 * (1 + u) ^ 2 * (C * ((1 + u) ^ 8)⁻¹) = 12 * C * ((1 + u) ^ 6)⁻¹ := by
  have : (1 + u) ≠ 0 := by positivity
  field_simp

/-- All of `ψ₀ … ψ₄` are bounded by `12 C (1 + u)⁻⁶` for `u ≥ 0`. -/
theorem bound_ψ {u : ℝ} (hu : 0 ≤ u) :
    |K.ψ0 u| ≤ 12 * K.C * ((1 + u) ^ 6)⁻¹ ∧ |K.ψ1 u| ≤ 12 * K.C * ((1 + u) ^ 6)⁻¹ ∧
    |K.ψ2 u| ≤ 12 * K.C * ((1 + u) ^ 6)⁻¹ ∧ |K.ψ3 u| ≤ 12 * K.C * ((1 + u) ^ 6)⁻¹ ∧
    |K.ψ4 u| ≤ 12 * K.C * ((1 + u) ^ 6)⁻¹ := by
  have hB : 0 ≤ K.C * ((1 + u) ^ 8)⁻¹ := mul_nonneg K.C_nonneg (by positivity)
  have e0 := K.b0 u hu
  have e1 := K.b1 u hu
  have e2 := K.b2 u hu
  have e3 := K.b3 u hu
  have e4 := K.b4 u hu
  rw [← twelve_bound hu]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := combo_le (p := 0) (q := 0) (r := 1) hu hB e0 e0 e0 le_rfl le_rfl zero_le_one
      (by nlinarith)
    simpa [ψ0] using this
  · have := combo_le (p := 0) (q := 2) (r := 1) hu hB e1 e0 e1 le_rfl (by norm_num) zero_le_one
      (by nlinarith)
    convert this using 2
    simp [ψ1]
  · have := combo_le (p := 2) (q := 4) (r := 1) hu hB e0 e1 e2 (by norm_num) (by norm_num)
      zero_le_one (by nlinarith)
    convert this using 2
    simp [ψ2]
  · have := combo_le (p := 6) (q := 6) (r := 1) hu hB e1 e2 e3 (by norm_num) (by norm_num)
      zero_le_one (by nlinarith)
    convert this using 2
    simp [ψ3]
  · have := combo_le (p := 12) (q := 8) (r := 1) hu hB e2 e3 e4 (by norm_num) (by norm_num)
      zero_le_one (by nlinarith)
    convert this using 2
    simp [ψ4]

end CutoffFn

/-! ### Two integrals with numerals filled in -/

theorem int6 {ε q : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) :
    IntegrableOn (fun ω => ((1 + ε * ω) ^ 6)⁻¹) (Ioi q) ∧
      ∫ ω in Ioi q, ((1 + ε * ω) ^ 6)⁻¹ = ((1 + ε * q) ^ 5)⁻¹ / (5 * ε) := by
  have := integral_inv_one_add_pow hε hq 4
  norm_num at this
  exact this

theorem int5 {ε q : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) :
    IntegrableOn (fun ω => ((1 + ε * ω) ^ 5)⁻¹) (Ioi q) := by
  have := (integral_inv_one_add_pow hε hq 3).1
  norm_num at this
  exact this

/-! ### The physical setup -/

variable (K : CutoffFn) (ħ c a : ℝ)

/-- Zero-point energy per unit plate area of one polarization of the modes with
normal wavenumber `q`, as an integral over transverse wavevectors `k ∈ ℝ²` with
density `d²k/(2π)²`. Each mode has wavenumber `κ = √(|k|² + q²)`, energy `½ħcκ`,
and is weighted by the cutoff `χ(εκ)`. -/
noncomputable def transverseEnergy (ε q : ℝ) : ℝ :=
  ∫ k : EuclideanSpace ℝ (Fin 2),
    1 / (2 * π) ^ 2 * ((1 / 2) * ħ * c * √(‖k‖ ^ 2 + q ^ 2) * K.χ (ε * √(‖k‖ ^ 2 + q ^ 2)))

/-- Zero-point energy per unit area between perfectly conducting plates a distance
`a` apart: normal wavenumbers `nπ/a`, one polarization for `n = 0`, two for
`n ≥ 1`. -/
noncomputable def energy (ε : ℝ) : ℝ :=
  transverseEnergy K ħ c ε 0 + ∑' n : ℕ, 2 * transverseEnergy K ħ c ε ((n + 1 : ℝ) * π / a)

/-- The same for a slab of free space of thickness `a`: the sum over normal modes
replaced by `(a/π) ∫ dq`. -/
noncomputable def bulk (ε : ℝ) : ℝ :=
  (a / π) * ∫ q in Ioi 0, 2 * transverseEnergy K ħ c ε q

/-! ### The longitudinal profile `f(q) = ∫_q^∞ ω² χ(εω) dω` -/

noncomputable def φ (ε ω : ℝ) : ℝ := ω ^ 2 * K.χ (ε * ω)
noncomputable def f (ε q : ℝ) : ℝ := ∫ ω in Ioi q, φ K ε ω

variable {K ħ c a}

theorem φ_eq {ε : ℝ} (hε : ε ≠ 0) (ω : ℝ) : φ K ε ω = K.ψ0 (ε * ω) / ε ^ 2 := by
  unfold φ CutoffFn.ψ0
  field_simp

theorem φ_cont (ε : ℝ) : Continuous (φ K ε) := by
  unfold φ; have := K.cont0; fun_prop

theorem abs_φ_le {ε ω : ℝ} (hε : 0 < ε) (hω : 0 ≤ ω) :
    |φ K ε ω| ≤ 12 * K.C / ε ^ 2 * ((1 + ε * ω) ^ 6)⁻¹ := by
  rw [φ_eq hε.ne', abs_div, abs_of_pos (by positivity : (0 : ℝ) < ε ^ 2)]
  have := (K.bound_ψ (mul_nonneg hε.le hω)).1
  rw [div_le_iff₀ (by positivity)]
  calc |K.ψ0 (ε * ω)| ≤ 12 * K.C * ((1 + ε * ω) ^ 6)⁻¹ := this
    _ = 12 * K.C / ε ^ 2 * ((1 + ε * ω) ^ 6)⁻¹ * ε ^ 2 := by field_simp

theorem integrableOn_φ {ε q : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) : IntegrableOn (φ K ε) (Ioi q) := by
  refine Integrable.mono' ((int6 hε hq).1.const_mul (12 * K.C / ε ^ 2))
    (φ_cont ε).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun ω hω => ?_)
  rw [Real.norm_eq_abs]
  exact abs_φ_le hε (le_trans hq (le_of_lt hω))

theorem abs_f_le {ε q : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) :
    |f K ε q| ≤ 12 * K.C / (5 * ε ^ 3) * ((1 + ε * q) ^ 5)⁻¹ := by
  have h1 : ‖∫ ω in Ioi q, φ K ε ω‖ ≤ ∫ ω in Ioi q, 12 * K.C / ε ^ 2 * ((1 + ε * ω) ^ 6)⁻¹ :=
    norm_integral_le_of_norm_le ((int6 hε hq).1.const_mul _)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun ω hω => by
        rw [Real.norm_eq_abs]; exact abs_φ_le hε (le_trans hq (le_of_lt hω))))
  rw [integral_const_mul, (int6 hε hq).2, Real.norm_eq_abs] at h1
  unfold f
  refine h1.trans (le_of_eq ?_)
  field_simp

theorem f_eq {ε q : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) :
    f K ε q = f K ε 0 - ∫ ω in (0 : ℝ)..q, φ K ε ω := by
  have := intervalIntegral.integral_interval_add_Ioi (integrableOn_φ (K := K) hε le_rfl)
    (integrableOn_φ hε hq)
  unfold f
  linarith

theorem f_hasDerivAt {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    HasDerivAt (f K ε) (-φ K ε q) q := by
  have hc := φ_cont (K := K) ε
  have hprim : HasDerivAt (fun u => ∫ ω in (0 : ℝ)..u, φ K ε ω) (φ K ε q) q :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine (hprim.const_sub (f K ε 0)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hq] with u hu
  exact f_eq hε (le_of_lt hu)

theorem f_contOn {ε : ℝ} (hε : 0 < ε) : ContinuousOn (f K ε) (Ici 0) := by
  have hc := φ_cont (K := K) ε
  have : Continuous fun u => f K ε 0 - ∫ ω in (0 : ℝ)..u, φ K ε ω :=
    continuous_const.sub (intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0)
  exact this.continuousOn.congr fun u hu => f_eq hε hu

/-! ### Step 1: the transverse integral -/

theorem le_sqrt_sq_add (x q : ℝ) (hx : 0 ≤ x) : x ≤ √(x ^ 2 + q ^ 2) := by
  calc x = √(x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ √(x ^ 2 + q ^ 2) := Real.sqrt_le_sqrt (by nlinarith)

/-- **Polar coordinates and substitution:** the transverse energy is `(ħc/4π) f(q)`. -/
theorem transverseEnergy_eq {ε q : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) :
    transverseEnergy K ħ c ε q = ħ * c / (4 * π) * f K ε q := by
  set κ : ℝ → ℝ := fun r => √(r ^ 2 + q ^ 2) with hκdef
  have hκc : Continuous κ := by rw [hκdef]; fun_prop
  have hκpos : ∀ r : ℝ, 0 < r → 0 < κ r := fun r hr => Real.sqrt_pos.mpr (by positivity)
  have hsub : ∫ r in Ioi 0, (φ K ε ∘ κ) r * (r / κ r) = ∫ ω in Ioi (κ 0), φ K ε ω := by
    refine integral_comp_mul_deriv_Ioi (f := κ) (f' := fun r => r / κ r) (g := φ K ε)
      hκc.continuousOn ?_ ?_ (φ_cont ε).continuousOn ?_ ?_
    · refine tendsto_atTop_mono (fun k => ?_) tendsto_id
      calc k ≤ |k| := le_abs_self k
        _ = √(k ^ 2) := (Real.sqrt_sq_eq_abs k).symm
        _ ≤ √(k ^ 2 + q ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    · intro x (hx : 0 < x)
      have := ((hasDerivAt_pow 2 x).add_const (q ^ 2)).sqrt (by positivity)
      refine HasDerivAt.hasDerivWithinAt ?_
      convert this using 1
      have := hκpos x hx
      simp only [hκdef] at this ⊢
      field_simp
      ring
    · refine ((integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_φ hε hq)).mono_set ?_
      rintro _ ⟨r, hr, rfl⟩
      calc q = √(q ^ 2) := (Real.sqrt_sq hq).symm
        _ ≤ √(r ^ 2 + q ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    · rw [integrableOn_Ici_iff_integrableOn_Ioi]
      refine Integrable.mono' ((int6 hε le_rfl).1.const_mul (12 * K.C / ε ^ 2))
        (((φ_cont ε).comp hκc).measurable.mul (measurable_id.div hκc.measurable)).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x (hx : 0 < x) => ?_)
      have hxk : x ≤ κ x := le_sqrt_sq_add x q hx.le
      have hk := hκpos x hx
      rw [Real.norm_eq_abs, Function.comp_apply, abs_mul, abs_of_nonneg (div_nonneg hx.le hk.le)]
      have h1 : x / κ x ≤ 1 := div_le_one_of_le₀ hxk hk.le
      have h2 := abs_φ_le (K := K) hε hk.le
      have h3 : ((1 + ε * κ x) ^ 6)⁻¹ ≤ ((1 + ε * x) ^ 6)⁻¹ := by
        apply inv_anti₀ (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        nlinarith
      have h4 : 0 ≤ 12 * K.C / ε ^ 2 := by have := K.C_nonneg; positivity
      calc |φ K ε (κ x)| * (x / κ x) ≤ |φ K ε (κ x)| * 1 :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ 12 * K.C / ε ^ 2 * ((1 + ε * κ x) ^ 6)⁻¹ := by rw [mul_one]; exact h2
        _ ≤ 12 * K.C / ε ^ 2 * ((1 + ε * x) ^ 6)⁻¹ := mul_le_mul_of_nonneg_left h3 h4
  have hκ0 : κ 0 = q := by simp [hκdef, Real.sqrt_sq hq]
  rw [hκ0] at hsub
  unfold transverseEnergy
  rw [integral_radial_fin_two (fun r => 1 / (2 * π) ^ 2 *
    ((1 / 2) * ħ * c * √(r ^ 2 + q ^ 2) * K.χ (ε * √(r ^ 2 + q ^ 2))))]
  have hpt : ∫ r in Ioi 0, r * (1 / (2 * π) ^ 2 *
      ((1 / 2) * ħ * c * √(r ^ 2 + q ^ 2) * K.χ (ε * √(r ^ 2 + q ^ 2)))) =
      ∫ r in Ioi 0, ħ * c / (8 * π ^ 2) * ((φ K ε ∘ κ) r * (r / κ r)) := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro r hr
    have hk := hκpos r hr
    simp only [Function.comp_apply, φ, hκdef] at hk ⊢
    field_simp
    ring
  rw [hpt, integral_const_mul, hsub]
  unfold f
  field_simp
  ring

/-! ### Step 2: plate and bulk energies in terms of `g(x) = f(xh)` -/

theorem bulk_eq (hħ : 0 < ħ) (hc : 0 < c) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    bulk K ħ c a ε = ħ * c / (2 * π) * ∫ x in Ioi 0, f K ε (x * (π / a)) := by
  unfold bulk
  have h1 : ∫ q in Ioi 0, 2 * transverseEnergy K ħ c ε q =
      ∫ q in Ioi 0, ħ * c / (2 * π) * f K ε q := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro q hq
    have hq' : 0 < q := hq
    simp only
    rw [transverseEnergy_eq hε hq'.le]
    field_simp
    ring
  rw [h1, integral_const_mul]
  have h2 := integral_comp_mul_right_Ioi (f K ε) 0 (by positivity : 0 < π / a)
  rw [zero_mul, smul_eq_mul] at h2
  rw [h2]
  field_simp

theorem energy_eq (ha : 0 < a) {ε : ℝ} (hε : 0 < ε)
    (hsum : Summable fun n : ℕ => f K ε (n * (π / a))) :
    energy K ħ c a ε = ħ * c / (4 * π) * f K ε 0
      + 2 * (ħ * c / (4 * π)) * ((∑' n : ℕ, f K ε (n * (π / a))) - f K ε 0) := by
  unfold energy
  rw [transverseEnergy_eq hε le_rfl]
  have h1 : ∑' n : ℕ, 2 * transverseEnergy K ħ c ε ((n + 1 : ℝ) * π / a) =
      ∑' n : ℕ, 2 * (ħ * c / (4 * π)) * f K ε (((n + 1 : ℕ) : ℝ) * (π / a)) := by
    congr 1
    funext n
    rw [transverseEnergy_eq hε (by positivity)]
    push_cast
    rw [mul_div_assoc]
    ring
  rw [h1, tsum_mul_left, hsum.tsum_eq_zero_add]
  simp

/-! ### Step 3: derivatives of `g`, and bounds -/

/-- `g⁽ᵏ⁺¹⁾(x) = -(h/ε²) (εh)ᵏ ψₖ(εhx)`. -/
noncomputable def gder (ε h : ℝ) (k : ℕ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(h / ε ^ 2) * (ε * h) ^ k * ψ (ε * h * x)

theorem gder_cont (ε h : ℝ) (k : ℕ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Continuous (gder ε h k ψ) := by
  unfold gder; fun_prop

theorem gder_hasDerivAt (ε h : ℝ) (k : ℕ) {ψ ψ' : ℝ → ℝ} (hψ : ∀ u, HasDerivAt ψ (ψ' u) u)
    (x : ℝ) : HasDerivAt (gder ε h k ψ) (gder ε h (k + 1) ψ' x) x := by
  have := ((hψ (ε * h * x)).comp x ((hasDerivAt_id x).const_mul (ε * h))).const_mul
    (-(h / ε ^ 2) * (ε * h) ^ k)
  unfold gder
  convert this using 1
  · funext y; simp
  · simp; ring

theorem abs_gder_le {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (k : ℕ) {ψ : ℝ → ℝ}
    (hψ : ∀ u, 0 ≤ u → |ψ u| ≤ 12 * K.C * ((1 + u) ^ 6)⁻¹) {x : ℝ} (hx : 0 ≤ x) :
    |gder ε h k ψ x| ≤ h / ε ^ 2 * (ε * h) ^ k * (12 * K.C) * ((1 + ε * h * x) ^ 6)⁻¹ := by
  unfold gder
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < h / ε ^ 2),
    abs_of_pos (by positivity : 0 < (ε * h) ^ k), mul_assoc _ (12 * K.C)]
  gcongr
  exact hψ _ (by positivity)

theorem tendsto_gder {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (k : ℕ) {ψ : ℝ → ℝ}
    (hψ : ∀ u, 0 ≤ u → |ψ u| ≤ 12 * K.C * ((1 + u) ^ 6)⁻¹) :
    Tendsto (gder ε h k ψ) atTop (𝓝 0) := by
  have hlim := (tendsto_inv_one_add_pow (mul_pos hε hh) 6 (by norm_num)).const_mul
    (h / ε ^ 2 * (ε * h) ^ k * (12 * K.C))
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ici_mem_atTop 0] with x hx
  rw [Real.norm_eq_abs]
  exact abs_gder_le (K := K) hε hh k hψ hx

theorem hyp {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    EulerMaclaurin.Hyp (fun x => f K ε (x * h)) (gder ε h 0 K.ψ0) (gder ε h 1 K.ψ1)
      (gder ε h 2 K.ψ2) (gder ε h 3 K.ψ3) (gder ε h 4 K.ψ4) where
  c0 := (f_contOn hε).comp (continuous_id.mul continuous_const).continuousOn
    fun x (hx : 0 ≤ x) => show 0 ≤ x * h from mul_nonneg hx hh.le
  c1 := (gder_cont ε h 0 K.contψ0).continuousOn
  c2 := (gder_cont ε h 1 K.contψ1).continuousOn
  c3 := (gder_cont ε h 2 K.contψ2).continuousOn
  c4 := (gder_cont ε h 3 K.contψ3).continuousOn
  c5 := (gder_cont ε h 4 K.contψ4).continuousOn
  d0 := fun x hx => by
    have := (f_hasDerivAt (K := K) hε (mul_pos hx hh)).comp x (hasDerivAt_mul_const h)
    convert this using 1
    · rfl
    unfold gder
    rw [φ_eq hε.ne', show ε * (x * h) = ε * h * x by ring]
    field_simp
  d1 := fun x _ => gder_hasDerivAt ε h 0 K.hasDerivAt_ψ0 x
  d2 := fun x _ => gder_hasDerivAt ε h 1 K.hasDerivAt_ψ1 x
  d3 := fun x _ => gder_hasDerivAt ε h 2 K.hasDerivAt_ψ2 x
  d4 := fun x _ => gder_hasDerivAt ε h 3 K.hasDerivAt_ψ3 x

theorem abs_g_le {ε h x : ℝ} (hε : 0 < ε) (hh : 0 < h) (hx : 0 ≤ x) :
    |f K ε (x * h)| ≤ 12 * K.C / (5 * ε ^ 3) * ((1 + ε * h * x) ^ 5)⁻¹ := by
  have := abs_f_le (K := K) hε (mul_nonneg hx hh.le)
  rwa [show ε * (x * h) = ε * h * x by ring] at this

theorem summable_g {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    Summable fun n : ℕ => f K ε (n * h) := by
  have hs : 0 < ε * h := mul_pos hε hh
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 5)).mul_left
      (12 * K.C / (5 * ε ^ 3) * ((ε * h) ^ 5)⁻¹)) ?_
  filter_upwards [Ici_mem_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.norm_eq_abs]
  refine (abs_g_le hε hh (Nat.cast_nonneg n)).trans ?_
  have hC : 0 ≤ 12 * K.C / (5 * ε ^ 3) := by have := K.C_nonneg; positivity
  have key : ((1 + ε * h * n) ^ 5)⁻¹ ≤ ((ε * h) ^ 5)⁻¹ * ((n : ℝ) ^ 5)⁻¹ := by
    rw [← mul_inv, ← mul_pow]
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    linarith
  calc 12 * K.C / (5 * ε ^ 3) * ((1 + ε * h * n) ^ 5)⁻¹
      ≤ 12 * K.C / (5 * ε ^ 3) * (((ε * h) ^ 5)⁻¹ * ((n : ℝ) ^ 5)⁻¹) :=
        mul_le_mul_of_nonneg_left key hC
    _ = _ := by ring

theorem integrable_g {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    IntegrableOn (fun x => f K ε (x * h)) (Ioi 0) := by
  refine Integrable.mono' ((int5 (mul_pos hε hh) le_rfl).const_mul (12 * K.C / (5 * ε ^ 3)))
    (((hyp (K := K) hε hh).c0.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x (hx : 0 < x) => ?_)
  rw [Real.norm_eq_abs]
  exact abs_g_le hε hh hx.le

theorem g5_integral_le {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    IntegrableOn (gder ε h 4 K.ψ4) (Ioi 0) ∧
      ∫ x in Ioi 0, |gder ε h 4 K.ψ4 x| ≤ 12 * K.C * h ^ 4 * ε / 5 := by
  have hs : 0 < ε * h := mul_pos hε hh
  have hbI := ((int6 hs le_rfl).1.const_mul (h / ε ^ 2 * (ε * h) ^ 4 * (12 * K.C)))
  have hb : ∀ x ∈ Ioi (0 : ℝ), |gder ε h 4 K.ψ4 x| ≤
      h / ε ^ 2 * (ε * h) ^ 4 * (12 * K.C) * ((1 + ε * h * x) ^ 6)⁻¹ :=
    fun x hx => abs_gder_le (K := K) hε hh 4 (fun u hu => (K.bound_ψ hu).2.2.2.2) (le_of_lt hx)
  have hint : IntegrableOn (gder ε h 4 K.ψ4) (Ioi 0) :=
    Integrable.mono' hbI ((gder_cont ε h 4 K.contψ4).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs]; exact hb x hx))
  refine ⟨hint, ?_⟩
  calc ∫ x in Ioi 0, |gder ε h 4 K.ψ4 x|
      ≤ ∫ x in Ioi 0, h / ε ^ 2 * (ε * h) ^ 4 * (12 * K.C) * ((1 + ε * h * x) ^ 6)⁻¹ :=
        setIntegral_mono_on hint.abs hbI measurableSet_Ioi hb
    _ = 12 * K.C * h ^ 4 * ε / 5 := by
        rw [integral_const_mul, (int6 hs le_rfl).2]
        field_simp
        ring

/-! ### Step 4: Euler–Maclaurin, and the result -/

/-- **Error bound.** For every admissible cutoff and every `ε > 0`,
`|E_plates(ε) - E_bulk(ε) + π²ħc/(720a³)| ≤ (6/5) ħ c C π³ ε / a⁴`. -/
theorem casimir_error_bound (hħ : 0 < ħ) (hc : 0 < c) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    |energy K ħ c a ε - bulk K ħ c a ε - (-π ^ 2 * ħ * c / (720 * a ^ 3))| ≤
      6 * ħ * c * K.C * π ^ 3 / (5 * a ^ 4) * ε := by
  set h := π / a with hhdef
  have hh : 0 < h := by positivity
  have hsum := summable_g (K := K) hε hh
  have H := hyp (K := K) hε hh
  have hl5 := (tendsto_inv_one_add_pow (mul_pos hε hh) 5 (by norm_num)).const_mul
    (12 * K.C / (5 * ε ^ 3))
  rw [mul_zero] at hl5
  have hl0 : Tendsto (fun x => f K ε (x * h)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hl5
    filter_upwards [Ici_mem_atTop 0] with x hx
    rw [Real.norm_eq_abs]
    exact abs_g_le (K := K) hε hh hx
  have em := EulerMaclaurin.euler_maclaurin H hsum (integrable_g hε hh)
    (g5_integral_le hε hh).1 hl0
    (tendsto_gder hε hh 0 fun u hu => (K.bound_ψ hu).1)
    (tendsto_gder hε hh 2 fun u hu => (K.bound_ψ hu).2.2.1)
  have hg1 : gder ε h 0 K.ψ0 0 = 0 := by simp [gder, K.ψ0_zero]
  have hg3 : gder ε h 2 K.ψ2 0 = -2 * h ^ 3 := by
    simp only [gder, mul_zero, K.ψ2_zero]
    field_simp
  rw [hg1, hg3, zero_mul] at em
  have h5 := (g5_integral_le (K := K) hε hh).2
  rw [energy_eq ha hε hsum, bulk_eq hħ hc ha hε, ← hhdef]
  have key : ∀ S I F0 : ℝ, ħ * c / (4 * π) * F0 + 2 * (ħ * c / (4 * π)) * (S - F0)
      - ħ * c / (2 * π) * I - (-π ^ 2 * ħ * c / (720 * a ^ 3)) =
      ħ * c / (2 * π) * (S - F0 / 2 - I - (-0 / 12 + -2 * h ^ 3 / 720)) := by
    intro S I F0
    rw [hhdef]
    field_simp
    ring
  rw [key, abs_mul, abs_of_pos (by positivity : 0 < ħ * c / (2 * π))]
  calc ħ * c / (2 * π) * |(∑' n : ℕ, f K ε (n * h)) - f K ε 0 / 2 - (∫ x in Ioi 0, f K ε (x * h))
        - (-0 / 12 + -2 * h ^ 3 / 720)|
      ≤ ħ * c / (2 * π) * (12 * K.C * h ^ 4 * ε / 5) := by
        gcongr
        exact em.trans h5
    _ = 6 * ħ * c * K.C * π ^ 3 / (5 * a ^ 4) * ε := by
        rw [hhdef]
        field_simp
        ring

/-- **Cutoff independence of the Casimir effect.** For every admissible cutoff
function `χ` (smooth, rapidly decaying, `χ(0) = 1`), the plate energy minus the
bulk energy converges to `-π²ħc/(720 a³)` as the cutoff is removed. -/
theorem casimir_cutoff_independent (hħ : 0 < ħ) (hc : 0 < c) (ha : 0 < a) :
    Tendsto (fun ε => energy K ħ c a ε - bulk K ħ c a ε) (𝓝[>] 0)
      (𝓝 (-π ^ 2 * ħ * c / (720 * a ^ 3))) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hB : Tendsto (fun ε : ℝ => 6 * ħ * c * K.C * π ^ 3 / (5 * a ^ 4) * ε) (𝓝[>] 0) (𝓝 0) := by
    have := ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (6 * ħ * c * K.C * π ^ 3 / (5 * a ^ 4))).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  refine squeeze_zero_norm' ?_ hB
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Real.norm_eq_abs]
  exact casimir_error_bound hħ hc ha hε

/-! ### The hypotheses are satisfiable: the exponential cutoff -/

theorem exp_neg_decay {u : ℝ} (hu : 0 ≤ u) : |exp (-u)| ≤ exp 1 * 40320 * ((1 + u) ^ 8)⁻¹ := by
  rw [abs_of_pos (exp_pos _), Real.exp_neg]
  have h := Real.pow_div_factorial_le_exp (1 + u) (by linarith) 8
  rw [Real.exp_add, show ((Nat.factorial 8 : ℕ) : ℝ) = 40320 by norm_num [Nat.factorial]] at h
  have h1 : (1 + u) ^ 8 ≤ exp 1 * 40320 * exp u := by
    have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 40320)).1 h
    linarith
  have hp : 0 < (1 + u) ^ 8 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hp, inv_mul_le_iff₀ (exp_pos u)]
  linarith

theorem hasDerivAt_exp_neg (u : ℝ) : HasDerivAt (fun x => exp (-x)) (-exp (-u)) u := by
  simpa using (hasDerivAt_neg u).exp

/-- The exponential cutoff `χ(u) = e^{-u}` is admissible. -/
noncomputable def expCutoff : CutoffFn where
  χ u := exp (-u)
  χ1 u := -exp (-u)
  χ2 u := exp (-u)
  χ3 u := -exp (-u)
  χ4 u := exp (-u)
  d0 u := hasDerivAt_exp_neg u
  d1 u := by convert (hasDerivAt_exp_neg u).neg using 1; simp
  d2 u := hasDerivAt_exp_neg u
  d3 u := by convert (hasDerivAt_exp_neg u).neg using 1; simp
  cont4 := by fun_prop
  at_zero := by simp
  C := exp 1 * 40320
  b0 _ hu := exp_neg_decay hu
  b1 _ hu := by rw [abs_neg]; exact exp_neg_decay hu
  b2 _ hu := exp_neg_decay hu
  b3 _ hu := by rw [abs_neg]; exact exp_neg_decay hu
  b4 _ hu := exp_neg_decay hu

/-- Sanity check: the general theorem applies to the exponential cutoff. -/
theorem casimir_exp_cutoff {ħ c a : ℝ} (hħ : 0 < ħ) (hc : 0 < c) (ha : 0 < a) :
    Tendsto (fun ε => energy expCutoff ħ c a ε - bulk expCutoff ħ c a ε) (𝓝[>] 0)
      (𝓝 (-π ^ 2 * ħ * c / (720 * a ^ 3))) :=
  casimir_cutoff_independent hħ hc ha

end StringTheory.CasimirGeneral
