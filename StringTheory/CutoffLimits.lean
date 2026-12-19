import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Cutoff limits: making "1 + 2 + 3 + ⋯ = -1/12" honest

This file contains the pure-math core of the cutoff-regularized Casimir
computations. No physics appears here.

With an exponential cutoff `e^{-tn}`, the divergent sums of mode energies become
convergent geometric-type series with closed forms in `x = e^{-t}`. Their
divergent parts as `t → 0⁺` are explicit poles (`1/t²`, `6/t⁴`, …). Once these
are subtracted, a finite limit remains, and it is exactly the zeta value:

* `tendsto_cutoff_1d`: `x/(1-x)² - 1/t² → -1/12`, i.e.
  `Σ n e^{-tn} = 1/t² - 1/12 + o(1)`.
* `tendsto_cutoff_3d`: the combination arising for parallel plates tends to
  `-1/360`, which yields the `-π²/720` Casimir energy.

## Method

Every expression is a rational function of `t` and `x = e^{-t}`. We clear
denominators to get a polynomial `N(t, x)`, replace `x` by its Taylor polynomial
`P(t)` with remainder `O(tᴷ)` (`Real.exp_bound`), and use an exact polynomial
identity

    N(t, x) - c tᵏ = tᵏ⁺¹ Q(t) + (x - P(t)) M(t, x)

checked by `ring`. (The polynomials `P`, `Q`, `M` were found with a computer
algebra system; Lean checks the identity itself, so they need not be trusted.)
-/

open Real Filter Topology Asymptotics Finset

namespace StringTheory.Cutoff

/-! ### General tools -/

/-- Taylor's theorem for `e^{-t}` near `0`, in big-O form. -/
theorem exp_neg_sub_taylor (K : ℕ) (hK : 0 < K) :
    (fun t : ℝ => exp (-t) - ∑ m ∈ range K, (-t) ^ m / m.factorial) =O[𝓝 0]
      (fun t => t ^ K) := by
  refine IsBigO.of_bound ((K.succ : ℝ) / (K.factorial * K)) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
  have ht' : |(-t)| ≤ 1 := by
    rw [abs_neg]
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact ht.le
  have h := Real.exp_bound ht' hK
  rw [abs_neg] at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  linarith [mul_comm (|t| ^ K) ((K.succ : ℝ) / (K.factorial * K))]

/-- If `N(t) = c tᵏ + O(tᵏ⁺¹)` near `0`, then `N(t) / tᵏ → c` as `t → 0⁺`. -/
theorem tendsto_div_pow_of_isBigO {N : ℝ → ℝ} {c : ℝ} {k : ℕ}
    (h : (fun t => N t - c * t ^ k) =O[𝓝 0] (fun t => t ^ (k + 1))) :
    Tendsto (fun t => N t / t ^ k) (𝓝[>] 0) (𝓝 c) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have h2 := (h.mono nhdsWithin_le_nhds).mul
    (isBigO_refl (fun t : ℝ => (t ^ k)⁻¹) (𝓝[>] 0))
  have h1 : (fun t => N t / t ^ k - c) =O[𝓝[>] 0] (fun t => t) := by
    refine h2.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      field_simp
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      field_simp
      ring
  exact h1.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)

theorem exp_neg_lt_one {t : ℝ} (ht : 0 < t) : exp (-t) < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)

/-- `(1 - e^{-t}) / t → 1` as `t → 0⁺`. -/
theorem tendsto_one_sub_exp_neg_div :
    Tendsto (fun t : ℝ => (1 - exp (-t)) / t) (𝓝[>] 0) (𝓝 1) := by
  have h : (fun t : ℝ => (1 - exp (-t)) - 1 * t ^ 1) =O[𝓝 0] (fun t => t ^ (1 + 1)) := by
    have := (exp_neg_sub_taylor 2 (by norm_num)).neg_left
    refine this.congr_left fun t => ?_
    simp [sum_range_succ]
    ring
  simpa using tendsto_div_pow_of_isBigO h

/-! ### One dimension: `Σ n e^{-tn} = 1/t² - 1/12 + o(1)` -/

/-- Numerator after clearing denominators in `x/(1-x)² - 1/t²`. -/
noncomputable def N1 (t x : ℝ) : ℝ := t ^ 2 * x - (1 - x) ^ 2
noncomputable def P1 (t : ℝ) : ℝ := t ^ 4 / 24 - t ^ 3 / 6 + t ^ 2 / 2 - t + 1
noncomputable def Q1 (t : ℝ) : ℝ := -t ^ 3 / 576 + t ^ 2 / 72 - t / 36 + 1 / 12
noncomputable def M1 (t x : ℝ) : ℝ := -t ^ 4 / 24 + t ^ 3 / 6 + t ^ 2 / 2 + t - x + 1

theorem N1_isBigO :
    (fun t : ℝ => N1 t (exp (-t)) - (-1 / 12) * t ^ 4) =O[𝓝 0] (fun t => t ^ (4 + 1)) := by
  have hP : ∀ t : ℝ, ∑ m ∈ range 5, (-t) ^ m / m.factorial = P1 t := by
    intro t; simp [sum_range_succ, Nat.factorial, P1]; ring
  have key : ∀ t x : ℝ, N1 t x - (-1 / 12) * t ^ 4 = t ^ 5 * Q1 t + (x - P1 t) * M1 t x := by
    intro t x; simp only [N1, P1, Q1, M1]; ring
  simp_rw [key]
  refine IsBigO.add ?_ ?_
  · have hQ : (fun t => Q1 t) =O[𝓝 0] (fun _ => (1 : ℝ)) :=
      ((by unfold Q1; fun_prop : Continuous Q1).tendsto 0).isBigO_one ℝ
    simpa using (isBigO_refl (fun t : ℝ => t ^ 5) _).mul hQ
  · have hr : (fun t => exp (-t) - P1 t) =O[𝓝 0] (fun t => t ^ 5) := by
      simpa [hP] using exp_neg_sub_taylor 5 (by norm_num)
    have hM : (fun t => M1 t (exp (-t))) =O[𝓝 0] (fun _ => (1 : ℝ)) :=
      ((by unfold M1; fun_prop : Continuous fun t => M1 t (exp (-t))).tendsto 0).isBigO_one ℝ
    simpa using hr.mul hM

/-- **The 1D cutoff limit.** With `x = e^{-t}`, `Σ n xⁿ = x/(1-x)²`, and
`x/(1-x)² - 1/t² → -1/12` as `t → 0⁺`. -/
theorem tendsto_cutoff_1d :
    Tendsto (fun t : ℝ => exp (-t) / (1 - exp (-t)) ^ 2 - 1 / t ^ 2) (𝓝[>] 0)
      (𝓝 (-1 / 12)) := by
  have hN := tendsto_div_pow_of_isBigO N1_isBigO
  have hD := tendsto_one_sub_exp_neg_div.pow 2
  have := hN.div hD (by norm_num)
  rw [one_pow, div_one] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h1 : 1 - exp (-t) ≠ 0 := (sub_pos.mpr (exp_neg_lt_one ht)).ne'
  simp only [Pi.div_apply, N1]
  field_simp

/-! ### Three dimensions: the parallel-plate combination tends to `-1/360` -/

noncomputable def N3 (t x : ℝ) : ℝ :=
  t ^ 3 * x * (1 + x) + 2 * t ^ 2 * x * (1 - x) + t * (1 + x) * (1 - x) ^ 2 - 6 * (1 - x) ^ 3

noncomputable def P3 (t : ℝ) : ℝ :=
  -t^7/5040 + t^6/720 - t^5/120 + t^4/24 - t^3/6 + t^2/2 - t + 1

noncomputable def Q3 (t : ℝ) : ℝ :=
  -t^14/128024064000 + t^13/8534937600 - t^12/870912000 + 157*t^11/18289152000
  - 19*t^10/381024000 + 253*t^9/1016064000 - 29*t^8/28224000 + 1661*t^7/508032000
  - t^6/134400 + 43*t^5/7257600 + 59*t^4/1209600 - 23*t^3/67200 + t^2/840
  - 31*t/10080 + 1/240

noncomputable def M3 (t x : ℝ) : ℝ :=
  t^15/25401600 - t^14/3175200 + t^13/518400 - t^12/120960 + t^11/75600 - t^10/21600
  - t^9/20160 - t^8*x/5040 + t^8/672 + t^7*x/5040 - t^7/336 - t^5*x/120 + t^5/120
  + t^4*x/12 + t^4/12 + t^3*x/2 + t^3/2 + 2*t^2 + t*x^2 - 6*t*x + 5*t + 6*x^2 - 12*x + 6

theorem N3_isBigO :
    (fun t : ℝ => N3 t (exp (-t)) - (-1 / 360) * t ^ 7) =O[𝓝 0] (fun t => t ^ (7 + 1)) := by
  have hP : ∀ t : ℝ, ∑ m ∈ range 8, (-t) ^ m / m.factorial = P3 t := by
    intro t; simp [sum_range_succ, Nat.factorial, P3]; ring
  have key : ∀ t x : ℝ,
      N3 t x - (-1 / 360) * t ^ 7 = t ^ 8 * Q3 t + (x - P3 t) * M3 t x := by
    intro t x; simp only [N3, P3, Q3, M3]; ring
  simp_rw [key]
  refine IsBigO.add ?_ ?_
  · have hQ : (fun t => Q3 t) =O[𝓝 0] (fun _ => (1 : ℝ)) :=
      ((by unfold Q3; fun_prop : Continuous Q3).tendsto 0).isBigO_one ℝ
    simpa using (isBigO_refl (fun t : ℝ => t ^ 8) _).mul hQ
  · have hr : (fun t => exp (-t) - P3 t) =O[𝓝 0] (fun t => t ^ 8) := by
      simpa [hP] using exp_neg_sub_taylor 8 (by norm_num)
    have hM : (fun t => M3 t (exp (-t))) =O[𝓝 0] (fun _ => (1 : ℝ)) :=
      ((by unfold M3; fun_prop : Continuous fun t => M3 t (exp (-t))).tendsto 0).isBigO_one ℝ
    simpa using hr.mul hM

/-- The combination of geometric-type sums that appears in the parallel-plate
computation (see `StringTheory.Casimir`), with `x = e^{-t}`:

    G(t) = x(1+x)/((1-x)³ t) + 2x/((1-x)² t²) + (1+x)/((1-x) t³) - 6/t⁴. -/
noncomputable def G3 (t : ℝ) : ℝ :=
  let x := exp (-t)
  x * (1 + x) / ((1 - x) ^ 3 * t) + 2 * x / ((1 - x) ^ 2 * t ^ 2)
    + (1 + x) / ((1 - x) * t ^ 3) - 6 / t ^ 4

/-- **The 3D cutoff limit.** `G(t) → -1/360` as `t → 0⁺`: all four poles
`1/t⁴, 1/t³, 1/t², 1/t` cancel. -/
theorem tendsto_cutoff_3d : Tendsto G3 (𝓝[>] 0) (𝓝 (-1 / 360)) := by
  have hN := tendsto_div_pow_of_isBigO N3_isBigO
  have hD := tendsto_one_sub_exp_neg_div.pow 3
  have := hN.div hD (by norm_num)
  rw [one_pow, div_one] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h1 : 1 - exp (-t) ≠ 0 := (sub_pos.mpr (exp_neg_lt_one ht)).ne'
  simp only [Pi.div_apply, N3, G3]
  field_simp

end StringTheory.Cutoff
