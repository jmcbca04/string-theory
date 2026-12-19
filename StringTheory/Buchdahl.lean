import Mathlib

/-!
# Buchdahl's theorem: no static star is more compact than `2M/R = 8/9`

H. A. Buchdahl, *General relativistic fluid spheres*, Phys. Rev. 116 (1959) 1027.

## Statement

A static, spherically symmetric ball of perfect fluid in general relativity, whose
density does not increase outward, satisfies

    2GM / (R c²) < 8/9,

whatever its equation of state. Equivalently `R > (9/8) R_s`, where `R_s = 2GM/c²`
is the Schwarzschild radius. Consequently the surface redshift is `z < 2`.

## Setup (units `G = c = 1`)

The star is described by `m(r)` (mass inside radius `r`), `ρ(r)` (density), `p(r)`
(pressure) and `ν(r)` (with `g_tt = -e^{2ν}`). Einstein's equations for a static
spherical perfect fluid reduce to the Tolman–Oppenheimer–Volkoff system

    m' = 4π r² ρ,
    ν' = (m + 4π r³ p) / (r (r - 2m)),
    p' = -(ρ + p) ν',

matched at the surface `r = R` to the exterior Schwarzschild solution:
`p(R) = 0` and `e^{ν(R)} = √(1 - 2M/R)` with `M = m(R)`.

## Proof

1. *Buchdahl's function* `F = e^ν (m/r³ + 4πp) / √(1 - 2m/r)` satisfies
   `F' = e^ν (4πρ - 3m/r³) / (r √(1 - 2m/r))`. If density does not increase
   outward, `ρ(r)` is at most the mean density `3m/(4πr³)` inside `r`, so `F' ≤ 0`
   and `F(r) ≥ F(R) = M/R³`.
2. The mean density `m/r³` also decreases outward, so `m(r)/r³ ≥ M/R³`.
3. Together these give `(e^ν)' ≥ (M/R³) r / √(1 - 2Mr²/R³)`, so
   `Ψ = e^ν + ½√(1 - 2Mr²/R³)` is non-decreasing: `Ψ(0) ≤ Ψ(R)`, i.e.
   `e^{ν(0)} ≤ (3√(1 - 2M/R) - 1)/2`. Since `e^{ν(0)} > 0`, `√(1 - 2M/R) > 1/3`.

No integrals are needed: every step is a monotonicity argument.

## Main results

* `buchdahl`: `2M/R < 8/9` for every `StaticStar`.
* `surface_redshift_lt_two`: the surface redshift satisfies `z < 2`.
* `buchdahl_sharp`, `buchdahl_iff`: Schwarzschild's uniform-density star satisfies every
  hypothesis and attains every compactness below `8/9`, so the bound is optimal (and the
  hypotheses are not contradictory).

## What is assumed

That Einstein's equations reduce to the TOV system above (the standard reduction
for a static spherically symmetric perfect fluid), and the regularity encoded in
`StaticStar`: the functions are continuous on `[0, R]` (in particular the central
redshift `ν(0)` is finite), there is no horizon inside the star (`2m(r) < r`),
and `m(0) = 0`.
-/

open Real Set

namespace StringTheory.Buchdahl

/-! ### Monotonicity helpers -/

theorem le_of_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hn : ∀ x ∈ Ioo a b, f' x ≤ 0) : f b ≤ f a := by
  have := antitoneOn_of_deriv_nonpos (convex_Icc a b) hc
    (fun x hx => by rw [interior_Icc] at hx; exact (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [interior_Icc] at hx; rw [(hd x hx).deriv]; exact hn x hx)
  exact this ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

theorem le_of_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hn : ∀ x ∈ Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  have := monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    (fun x hx => by rw [interior_Icc] at hx; exact (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [interior_Icc] at hx; rw [(hd x hx).deriv]; exact hn x hx)
  exact this ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-! ### Static stars -/

/-- The metric derivative `ν' = (m + 4π r³ p) / (r (r - 2m))` from the TOV system. -/
noncomputable def nuPrime (m p : ℝ) (r : ℝ) : ℝ := (m + 4 * π * r ^ 3 * p) / (r * (r - 2 * m))

/-- A static, spherically symmetric perfect-fluid star of radius `R` obeying the
Tolman–Oppenheimer–Volkoff equations (units `G = c = 1`). -/
structure StaticStar where
  /-- radius -/
  R : ℝ
  /-- mass inside radius `r` -/
  m : ℝ → ℝ
  /-- energy density -/
  ρ : ℝ → ℝ
  /-- pressure -/
  p : ℝ → ℝ
  /-- metric potential, `g_tt = -e^{2ν}` -/
  ν : ℝ → ℝ
  R_pos : 0 < R
  m_cont : ContinuousOn m (Icc 0 R)
  p_cont : ContinuousOn p (Icc 0 R)
  ν_cont : ContinuousOn ν (Icc 0 R)
  /-- `m' = 4π r² ρ` -/
  mass_eq : ∀ r ∈ Ioo 0 R, HasDerivAt m (4 * π * r ^ 2 * ρ r) r
  /-- `ν' = (m + 4π r³ p) / (r (r - 2m))` -/
  metric_eq : ∀ r ∈ Ioo 0 R, HasDerivAt ν (nuPrime (m r) (p r) r) r
  /-- `p' = -(ρ + p) ν'` (hydrostatic equilibrium) -/
  tov_eq : ∀ r ∈ Ioo 0 R, HasDerivAt p (-(ρ r + p r) * nuPrime (m r) (p r) r) r
  m_zero : m 0 = 0
  /-- no horizon inside or at the surface of the star -/
  no_horizon : ∀ r ∈ Ioc 0 R, 2 * m r < r
  /-- the pressure vanishes at the surface -/
  surface_pressure : p R = 0
  /-- matching to the exterior Schwarzschild metric -/
  surface_match : exp (ν R) = √(1 - 2 * m R / R)
  /-- the density does not increase outward -/
  density_antitone : AntitoneOn ρ (Ioo 0 R)

namespace StaticStar

variable (S : StaticStar)

/-- `1 - 2m(r)/r`, which is `g^{rr}`. -/
noncomputable def w (r : ℝ) : ℝ := 1 - 2 * S.m r / r

theorem w_pos {r : ℝ} (hr : r ∈ Ioc 0 S.R) : 0 < S.w r := by
  have h := S.no_horizon r hr
  unfold w
  rw [sub_pos, div_lt_one hr.1]
  exact h

/-- Buchdahl's function `F = e^ν (m/r³ + 4πp) / √(1 - 2m/r)`. -/
noncomputable def F (r : ℝ) : ℝ := exp (S.ν r) * (S.m r / r ^ 3 + 4 * π * S.p r) / √(S.w r)

theorem hasDerivAt_w {r : ℝ} (hr : r ∈ Ioo 0 S.R) :
    HasDerivAt S.w (-(2 * (4 * π * r ^ 2 * S.ρ r) * r - 2 * S.m r) / r ^ 2) r := by
  have := (((S.mass_eq r hr).const_mul 2).div (hasDerivAt_id r) hr.1.ne').const_sub 1
  unfold w
  convert this using 1
  · rfl
  · simp only [id, mul_one]
    ring

theorem hasDerivAt_F {r : ℝ} (hr : r ∈ Ioo 0 S.R) :
    HasDerivAt S.F (exp (S.ν r) * (4 * π * S.ρ r - 3 * S.m r / r ^ 3) / (r * √(S.w r))) r := by
  have hr0 : r ≠ 0 := hr.1.ne'
  have hwpos := S.w_pos ⟨hr.1, hr.2.le⟩
  have he := (S.metric_eq r hr).exp
  have hA := ((S.mass_eq r hr).div (hasDerivAt_pow 3 r) (pow_ne_zero 3 hr0)).add
    ((S.tov_eq r hr).const_mul (4 * π))
  have hs := (S.hasDerivAt_w hr).sqrt hwpos.ne'
  have hsne : √(S.w r) ≠ 0 := (Real.sqrt_pos.mpr hwpos).ne'
  have := (he.mul hA).div hs hsne
  unfold F
  convert this using 1
  have hsq : √(S.w r) ^ 2 = S.w r := Real.sq_sqrt hwpos.le
  have hw : S.w r = 1 - 2 * S.m r / r := rfl
  have hrm : r - 2 * S.m r ≠ 0 := by
    have := S.no_horizon r ⟨hr.1, hr.2.le⟩; linarith
  have hrm' : r - S.m r * 2 ≠ 0 := by rwa [mul_comm]
  simp only [nuPrime, Pi.add_apply, Pi.div_apply, Pi.mul_apply, Nat.cast_ofNat]
  field_simp
  rw [hsq, hw]
  field_simp
  ring

/-! ### Step 1: density below the mean density -/

/-- Since the density does not increase outward, the density at `r` is at most the mean
density inside `r`: `(4π/3) r³ ρ(r) ≤ m(r)`. -/
theorem mean_density_ge {r : ℝ} (hr : r ∈ Ioo 0 S.R) : 4 * π / 3 * r ^ 3 * S.ρ r ≤ S.m r := by
  have key := le_of_deriv_nonneg (f := fun s => S.m s - 4 * π / 3 * s ^ 3 * S.ρ r)
    (f' := fun s => 4 * π * s ^ 2 * S.ρ s - 4 * π / 3 * (3 * s ^ 2) * S.ρ r) hr.1.le
    ((S.m_cont.mono (Icc_subset_Icc le_rfl hr.2.le)).sub (by fun_prop))
    (fun s hs => by
      have hs' : s ∈ Ioo 0 S.R := ⟨hs.1, hs.2.trans hr.2⟩
      have := (S.mass_eq s hs').sub (((hasDerivAt_pow 3 s).const_mul (4 * π / 3)).mul_const (S.ρ r))
      convert this using 1)
    (fun s hs => by
      have hs' : s ∈ Ioo 0 S.R := ⟨hs.1, hs.2.trans hr.2⟩
      have hρ : S.ρ r ≤ S.ρ s := S.density_antitone hs' hr hs.2.le
      have : 0 ≤ 4 * π * s ^ 2 := by positivity
      nlinarith)
  simp only [S.m_zero] at key
  linarith

/-! ### Step 2: Buchdahl's function decreases outward -/

theorem w_cont {a : ℝ} (ha : 0 < a) : ContinuousOn S.w (Icc a S.R) := by
  unfold w
  exact continuousOn_const.sub (((continuousOn_const.mul (S.m_cont.mono
    (Icc_subset_Icc ha.le le_rfl)))).div continuousOn_id (fun x hx => (ha.trans_le hx.1).ne'))

theorem F_cont {a : ℝ} (ha : 0 < a) : ContinuousOn S.F (Icc a S.R) := by
  have hsub : Icc a S.R ⊆ Icc 0 S.R := Icc_subset_Icc ha.le le_rfl
  unfold F
  refine ContinuousOn.div ?_ (S.w_cont ha).sqrt (fun x hx =>
    (Real.sqrt_pos.mpr (S.w_pos ⟨ha.trans_le hx.1, hx.2⟩)).ne')
  exact ((S.ν_cont.mono hsub).rexp).mul (((S.m_cont.mono hsub).div (continuousOn_pow 3)
    (fun x hx => pow_ne_zero 3 (ha.trans_le hx.1).ne')).add
    (continuousOn_const.mul (S.p_cont.mono hsub)))

theorem F_deriv_nonpos {r : ℝ} (hr : r ∈ Ioo 0 S.R) :
    exp (S.ν r) * (4 * π * S.ρ r - 3 * S.m r / r ^ 3) / (r * √(S.w r)) ≤ 0 := by
  have hm := S.mean_density_ge hr
  have hr3 : 0 < r ^ 3 := pow_pos hr.1 3
  have h : 4 * π * S.ρ r - 3 * S.m r / r ^ 3 ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hr3]; linarith
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h)
    (mul_nonneg hr.1.le (Real.sqrt_nonneg _))

/-- `k = M/R³`, the mean density of the whole star (up to `4π/3`). -/
noncomputable def k : ℝ := S.m S.R / S.R ^ 3

theorem F_surface : S.F S.R = S.k := by
  have hw : S.w S.R = 1 - 2 * S.m S.R / S.R := rfl
  have hs : √(S.w S.R) ≠ 0 := (Real.sqrt_pos.mpr (S.w_pos ⟨S.R_pos, le_rfl⟩)).ne'
  unfold F k
  rw [S.surface_pressure, S.surface_match, ← hw]
  field_simp
  ring

theorem k_le_F {r : ℝ} (hr : r ∈ Ioo 0 S.R) : S.k ≤ S.F r := by
  rw [← S.F_surface]
  exact le_of_deriv_nonpos hr.2.le (S.F_cont hr.1)
    (fun x hx => S.hasDerivAt_F ⟨hr.1.trans hx.1, hx.2⟩)
    (fun x hx => S.F_deriv_nonpos ⟨hr.1.trans hx.1, hx.2⟩)

/-- The mean density `m(r)/r³` also decreases outward. -/
theorem k_le_mean {r : ℝ} (hr : r ∈ Ioo 0 S.R) : S.k ≤ S.m r / r ^ 3 := by
  have hsub : Icc r S.R ⊆ Icc 0 S.R := Icc_subset_Icc hr.1.le le_rfl
  exact le_of_deriv_nonpos (f := fun x => S.m x / x ^ 3)
    (f' := fun x => (4 * π * x ^ 2 * S.ρ x * x ^ 3 - S.m x * (3 * x ^ 2)) / (x ^ 3) ^ 2) hr.2.le
    ((S.m_cont.mono hsub).div (continuousOn_pow 3)
      (fun x hx => pow_ne_zero 3 (hr.1.trans_le hx.1).ne'))
    (fun x hx => by
      have hx' : x ∈ Ioo 0 S.R := ⟨hr.1.trans hx.1, hx.2⟩
      have := (S.mass_eq x hx').div (hasDerivAt_pow 3 x) (pow_ne_zero 3 hx'.1.ne')
      convert this using 1)
    (fun x hx => by
      have hx' : x ∈ Ioo 0 S.R := ⟨hr.1.trans hx.1, hx.2⟩
      have hm := S.mean_density_ge hx'
      have hx2 : 0 ≤ x ^ 2 := by positivity
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      nlinarith)

/-! ### Step 3: the comparison function -/

/-- `1 - 2k r²`, the value of `1 - 2m/r` for the uniform-density star with the same `M/R³`. -/
noncomputable def v (r : ℝ) : ℝ := 1 - 2 * S.k * r ^ 2

theorem w_le_v {r : ℝ} (hr : r ∈ Ioo 0 S.R) : S.w r ≤ S.v r := by
  have h := S.k_le_mean hr
  have hr3 : (0 : ℝ) < r ^ 3 := pow_pos hr.1 3
  have hw : S.w r = 1 - 2 * (S.m r / r ^ 3) * r ^ 2 := by
    unfold w; field_simp
  rw [hw]; unfold v
  have : S.k * r ^ 2 ≤ S.m r / r ^ 3 * r ^ 2 := mul_le_mul_of_nonneg_right h (by positivity)
  linarith

theorem v_pos {r : ℝ} (hr : r ∈ Ioo 0 S.R) : 0 < S.v r :=
  (S.w_pos ⟨hr.1, hr.2.le⟩).trans_le (S.w_le_v hr)

theorem v_surface : S.v S.R = S.w S.R := by
  unfold v w k
  field_simp

/-- `(e^ν)' = r F / √(1 - 2m/r)`. -/
theorem exp_nu_deriv {r : ℝ} (hr : r ∈ Ioo 0 S.R) :
    exp (S.ν r) * nuPrime (S.m r) (S.p r) r = r * S.F r / √(S.w r) := by
  have hwpos := S.w_pos ⟨hr.1, hr.2.le⟩
  have hsq : √(S.w r) ^ 2 = S.w r := Real.sq_sqrt hwpos.le
  have hsne : √(S.w r) ≠ 0 := (Real.sqrt_pos.mpr hwpos).ne'
  have hr0 : r ≠ 0 := hr.1.ne'
  have hrm : r - 2 * S.m r ≠ 0 := by
    have := S.no_horizon r ⟨hr.1, hr.2.le⟩; linarith
  have hrm' : r - S.m r * 2 ≠ 0 := by rwa [mul_comm]
  have hw : S.w r = 1 - 2 * S.m r / r := rfl
  unfold F nuPrime
  rw [show ∀ X : ℝ, r * (X / √(S.w r)) / √(S.w r) = r * X / √(S.w r) ^ 2 by
    intro X; field_simp, hsq, hw]
  field_simp

/-- Buchdahl's comparison function `Ψ = e^ν + ½ √(1 - 2k r²)` does not decrease outward. -/
theorem central_bound (hk : 0 < S.k) :
    exp (S.ν 0) + 1 / 2 ≤ exp (S.ν S.R) + √(S.v S.R) / 2 := by
  have h := le_of_deriv_nonneg (f := fun r => exp (S.ν r) + √(S.v r) / 2)
    (f' := fun r => exp (S.ν r) * nuPrime (S.m r) (S.p r) r
      + (-(2 * S.k * (2 * r))) / (2 * √(S.v r)) / 2) S.R_pos.le
    ((S.ν_cont.rexp).add (by unfold v; fun_prop))
    (fun r hr => by
      have hv := (((hasDerivAt_pow 2 r).const_mul (2 * S.k)).const_sub 1).sqrt (S.v_pos hr).ne'
      have := ((S.metric_eq r hr).exp).add (hv.div_const 2)
      convert this using 1
      · ext x; simp only [Pi.add_apply, v]
      · simp only [v]; push_cast; ring)
    (fun r hr => by
      rw [S.exp_nu_deriv hr]
      have hF := S.k_le_F hr
      have hwpos := S.w_pos ⟨hr.1, hr.2.le⟩
      have hvpos := S.v_pos hr
      have hsw := Real.sqrt_pos.mpr hwpos
      have hsv := Real.sqrt_pos.mpr hvpos
      have hle : √(S.w r) ≤ √(S.v r) := Real.sqrt_le_sqrt (S.w_le_v hr)
      have h1 : r * S.k / √(S.v r) ≤ r * S.F r / √(S.w r) := by
        calc r * S.k / √(S.v r) ≤ r * S.k / √(S.w r) :=
              div_le_div_of_nonneg_left (mul_nonneg hr.1.le hk.le) hsw hle
          _ ≤ r * S.F r / √(S.w r) := by gcongr; exact hr.1.le
      have h2 : (-(2 * S.k * (2 * r))) / (2 * √(S.v r)) / 2 = -(r * S.k / √(S.v r)) := by
        field_simp
      rw [h2]
      linarith)
  simpa [v, sq] using h

end StaticStar

/-! ### Buchdahl's theorem -/

/-- **Buchdahl's theorem** (1959). A static, spherically symmetric perfect-fluid star
whose density does not increase outward satisfies `2M/R < 8/9` (units `G = c = 1`),
whatever its equation of state. -/
theorem buchdahl (S : StaticStar) : 2 * S.m S.R / S.R < 8 / 9 := by
  have hR := S.R_pos
  rcases le_or_gt S.k 0 with hk | hk
  · have : S.m S.R ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hk (pow_pos hR 3).le
      unfold StaticStar.k at this
      rwa [div_mul_cancel₀ _ (pow_pos hR 3).ne'] at this
    have : 2 * S.m S.R / S.R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le
    linarith
  · have h := S.central_bound hk
    rw [S.v_surface, S.surface_match] at h
    have hw : S.w S.R = 1 - 2 * S.m S.R / S.R := rfl
    rw [hw] at h
    have he := exp_pos (S.ν 0)
    have hs : 1 / 3 < √(1 - 2 * S.m S.R / S.R) := by linarith
    have hwpos : 0 ≤ 1 - 2 * S.m S.R / S.R := (S.w_pos ⟨hR, le_rfl⟩).le
    have hsq := Real.sq_sqrt hwpos
    nlinarith [Real.sqrt_nonneg (1 - 2 * S.m S.R / S.R)]

/-- The surface redshift of a Buchdahl star is less than 2:
`z = 1/√(1 - 2M/R) - 1 < 2`. -/
theorem surface_redshift_lt_two (S : StaticStar) :
    1 / √(1 - 2 * S.m S.R / S.R) - 1 < 2 := by
  have hb := buchdahl S
  have hs : 1 / 3 < √(1 - 2 * S.m S.R / S.R) := by
    rw [show (1 : ℝ) / 3 = √(1 / 9) by
      rw [show (1 : ℝ) / 9 = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hpos : 0 < √(1 - 2 * S.m S.R / S.R) := by linarith
  rw [div_sub_one hpos.ne', div_lt_iff₀ hpos]
  linarith

/-! ### Sharpness: Schwarzschild's uniform-density star

For uniform density `ρ₀ = 3M/(4πR³)` the TOV system has the exact solution
(Schwarzschild 1916), with `y(r) = √(1 - 2Mr²/R³)` and `Y = y(R)`,

    m = M r³/R³,   p = ρ₀ (y - Y)/(3Y - y),   e^ν = (3Y - y)/2.

It is regular exactly when `3Y > 1`, i.e. `2M/R < 8/9`; so every compactness below
`8/9` is attained, and Buchdahl's bound cannot be improved. -/

namespace Uniform

variable (K : ℝ)

/-- `y(r) = √(1 - 2K r²)`. -/
noncomputable def y (r : ℝ) : ℝ := √(1 - 2 * K * r ^ 2)

theorem hasDerivAt_y {r : ℝ} (h : 0 < 1 - 2 * K * r ^ 2) :
    HasDerivAt (y K) (-(2 * K * r) / y K r) r := by
  have := (((hasDerivAt_pow 2 r).const_mul (2 * K)).const_sub 1).sqrt h.ne'
  unfold y
  convert this using 1
  have hs : √(1 - 2 * K * r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  field_simp
  push_cast
  ring

theorem continuous_y : Continuous (y K) := by unfold y; fun_prop

end Uniform

/-- Schwarzschild's uniform-density star of mass `M` and radius `R`, for `2M/R < 8/9`. -/
noncomputable def uniformStar (M R : ℝ) (hR : 0 < R) (hM : 0 ≤ M) (hb : 2 * M / R < 8 / 9) :
    StaticStar :=
  let K := M / R ^ 3
  let ρ₀ := 3 * K / (4 * π)
  let Y := Uniform.y K R
  have hK : 0 ≤ K := by positivity
  have hKR : 2 * K * R ^ 2 = 2 * M / R := by simp only [K]; field_simp
  have hpos : ∀ r ∈ Icc 0 R, 0 < 1 - 2 * K * r ^ 2 := fun r hr => by
    have : K * r ^ 2 ≤ K * R ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 2) hK
    linarith
  have hY : 1 / 3 < Y := by
    show 1 / 3 < √(1 - 2 * K * R ^ 2)
    rw [hKR, show (1 : ℝ) / 3 = √(1 / 9) by
      rw [show (1 : ℝ) / 9 = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hy1 : ∀ r, Uniform.y K r ≤ 1 := fun r => by
    unfold Uniform.y
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg r]
  have hden : ∀ r, 0 < 3 * Y - Uniform.y K r := fun r => by linarith [hy1 r]
  { R := R
    m := fun r => K * r ^ 3
    ρ := fun _ => ρ₀
    p := fun r => ρ₀ * (Uniform.y K r - Y) / (3 * Y - Uniform.y K r)
    ν := fun r => Real.log ((3 * Y - Uniform.y K r) / 2)
    R_pos := hR
    m_cont := by fun_prop
    p_cont :=
      ((continuous_const.mul ((Uniform.continuous_y K).sub continuous_const)).continuousOn).div
        ((continuous_const.sub (Uniform.continuous_y K)).continuousOn) (fun r _ => (hden r).ne')
    ν_cont :=
      (((continuous_const.sub (Uniform.continuous_y K)).div_const 2).continuousOn).log
        (fun r _ => by simp only [Pi.sub_apply]; linarith [hden r])
    mass_eq := fun r hr => by
      have := (hasDerivAt_pow 3 r).const_mul K
      convert this using 1
      simp only [ρ₀]
      field_simp
      push_cast
      ring
    metric_eq := fun r hr => by
      have h1 := hpos r ⟨hr.1.le, hr.2.le⟩
      have hyd := Uniform.hasDerivAt_y K h1
      have := ((hyd.const_sub (3 * Y)).div_const 2).log (by linarith [hden r])
      convert this using 1
      have hy : Uniform.y K r ^ 2 = 1 - 2 * K * r ^ 2 := Real.sq_sqrt h1.le
      have hyp : 0 < Uniform.y K r := Real.sqrt_pos.mpr h1
      have hd := hden r
      have hr0 := hr.1.ne'
      have hrr : r - 2 * (K * r ^ 3) = r * Uniform.y K r ^ 2 := by rw [hy]; ring
      unfold nuPrime
      rw [hrr]
      simp only [ρ₀]
      field_simp
      ring
    tov_eq := fun r hr => by
      have h1 := hpos r ⟨hr.1.le, hr.2.le⟩
      have hyd := Uniform.hasDerivAt_y K h1
      have hd := hden r
      have := ((hyd.sub_const Y).const_mul ρ₀).div (hyd.const_sub (3 * Y)) hd.ne'
      convert this using 1
      have hy : Uniform.y K r ^ 2 = 1 - 2 * K * r ^ 2 := Real.sq_sqrt h1.le
      have hyp : 0 < Uniform.y K r := Real.sqrt_pos.mpr h1
      have hr0 := hr.1.ne'
      have hrr : r - 2 * (K * r ^ 3) = r * Uniform.y K r ^ 2 := by rw [hy]; ring
      unfold nuPrime
      rw [hrr]
      simp only [ρ₀]
      field_simp
      ring
    m_zero := by simp
    no_horizon := fun r hr => by
      have := hpos r ⟨hr.1.le, hr.2⟩
      have : 2 * K * r ^ 2 * r < r := by nlinarith [hr.1]
      nlinarith
    surface_pressure := by
      show ρ₀ * (Y - Y) / (3 * Y - Y) = 0
      simp
    surface_match := by
      have hd := hden R
      rw [Real.exp_log (by linarith)]
      show (3 * Y - Y) / 2 = √(1 - 2 * (K * R ^ 3) / R)
      rw [show 2 * (K * R ^ 3) / R = 2 * K * R ^ 2 by field_simp]
      simp only [Y, Uniform.y]
      ring
    density_antitone := fun _ _ _ _ _ => le_rfl }

/-- **Buchdahl's bound is sharp.** Every compactness `0 ≤ 2M/R < 8/9` is realized by a
static star satisfying all the hypotheses of `buchdahl` (Schwarzschild's
uniform-density interior solution). -/
theorem buchdahl_sharp (M R : ℝ) (hR : 0 < R) (hM : 0 ≤ M) (hb : 2 * M / R < 8 / 9) :
    ∃ S : StaticStar, S.R = R ∧ S.m S.R = M := by
  refine ⟨uniformStar M R hR hM hb, rfl, ?_⟩
  show M / R ^ 3 * R ^ 3 = M
  field_simp

/-- The full answer: a compactness `c ≥ 0` belongs to some static star of this kind
iff `c < 8/9`. -/
theorem buchdahl_iff (c : ℝ) (hc : 0 ≤ c) :
    (∃ S : StaticStar, 2 * S.m S.R / S.R = c) ↔ c < 8 / 9 := by
  constructor
  · rintro ⟨S, rfl⟩
    exact buchdahl S
  · intro h
    obtain ⟨S, hSR, hSm⟩ := buchdahl_sharp (c / 2) 1 one_pos (by linarith) (by linarith)
    exact ⟨S, by rw [hSm, hSR]; ring⟩

end StringTheory.Buchdahl
