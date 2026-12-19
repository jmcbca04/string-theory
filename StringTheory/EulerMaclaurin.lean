import Mathlib

/-!
# The Euler–Maclaurin formula (to fourth order, with remainder)

For a function `g` on `[0, ∞)` that is five times differentiable and decays,

    Σ_{n≥0} g(n) - g(0)/2 - ∫₀^∞ g  =  -g'(0)/12 + g'''(0)/720 + R,
    |R| ≤ ∫₀^∞ |g⁽⁵⁾|.

The coefficients are `-B₂/2!` and `-B₄/4!` with Bernoulli numbers `B₂ = 1/6`,
`B₄ = -1/30`. This is the tool that turns "regularized sums" into honest limits.

## Proof idea

On `[0, 1]` let `Pₖ = Bₖ(x)/k!` (Bernoulli polynomials), so `P'ₖ₊₁ = Pₖ`. The single
function

    Φ = g P₁ - g' P₂ + g'' P₃ - g''' P₄ + g'''' P₅

has derivative `g + g⁽⁵⁾ P₅` (the other terms telescope), so one application of
the fundamental theorem of calculus on each `[n, n+1]` gives the formula interval
by interval. Summing and letting `N → ∞` gives the result.

We pass derivatives explicitly as functions `g₁, …, g₅` with `HasDerivAt`
hypotheses on `(0, ∞)`, which is convenient for applications.
-/

open Real Filter Topology MeasureTheory Set intervalIntegral

namespace StringTheory.EulerMaclaurin

/-! ### Bernoulli polynomials divided by factorials -/

noncomputable def P1 (x : ℝ) : ℝ := x - 1 / 2
noncomputable def P2 (x : ℝ) : ℝ := (x ^ 2 - x + 1 / 6) / 2
noncomputable def P3 (x : ℝ) : ℝ := (x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x) / 6
noncomputable def P4 (x : ℝ) : ℝ := (x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) / 24
noncomputable def P5 (x : ℝ) : ℝ := (x ^ 5 - 5 / 2 * x ^ 4 + 5 / 3 * x ^ 3 - 1 / 6 * x) / 120

theorem hasDerivAt_P1 (y : ℝ) : HasDerivAt P1 1 y := by
  unfold P1
  simpa using (hasDerivAt_id y).sub_const (1 / 2 : ℝ)

theorem hasDerivAt_P2 (y : ℝ) : HasDerivAt P2 (P1 y) y := by
  have := (((hasDerivAt_pow 2 y).sub (hasDerivAt_id y)).add_const (1 / 6 : ℝ)).div_const 2
  unfold P2 P1
  convert this using 1
  simp
  ring

theorem hasDerivAt_P3 (y : ℝ) : HasDerivAt P3 (P2 y) y := by
  have := ((((hasDerivAt_pow 3 y).sub ((hasDerivAt_pow 2 y).const_mul (3 / 2 : ℝ))).add
    ((hasDerivAt_id y).const_mul (1 / 2 : ℝ)))).div_const 6
  unfold P3 P2
  convert this using 1
  · funext _; simp
  · simp; ring

theorem hasDerivAt_P4 (y : ℝ) : HasDerivAt P4 (P3 y) y := by
  have := (((((hasDerivAt_pow 4 y).sub ((hasDerivAt_pow 3 y).const_mul (2 : ℝ))).add
    (hasDerivAt_pow 2 y)).sub_const (1 / 30 : ℝ))).div_const 24
  unfold P4 P3
  convert this using 1
  · simp; ring

theorem hasDerivAt_P5 (y : ℝ) : HasDerivAt P5 (P4 y) y := by
  have := (((((hasDerivAt_pow 5 y).sub ((hasDerivAt_pow 4 y).const_mul (5 / 2 : ℝ))).add
    ((hasDerivAt_pow 3 y).const_mul (5 / 3 : ℝ))).sub
    ((hasDerivAt_id y).const_mul (1 / 6 : ℝ)))).div_const 120
  unfold P5 P4
  convert this using 1
  · funext _; simp
  · simp; ring

theorem abs_P5_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |P5 x| ≤ 1 := by
  unfold P5
  have a2 : x ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have a3 : x ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  have a4 : x ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  have a5 : x ^ 5 ≤ 1 := pow_le_one₀ h0 h1
  have b3 : 0 ≤ x ^ 3 := by positivity
  have b4 : 0 ≤ x ^ 4 := by positivity
  have b5 : 0 ≤ x ^ 5 := by positivity
  rw [abs_le]
  constructor <;> linarith

/-! ### Hypotheses -/

/-- `g, g₁, …, g₅` are continuous on `[0, ∞)` and `gₖ' = gₖ₊₁` on `(0, ∞)`. -/
structure Hyp (g g1 g2 g3 g4 g5 : ℝ → ℝ) : Prop where
  c0 : ContinuousOn g (Ici 0)
  c1 : ContinuousOn g1 (Ici 0)
  c2 : ContinuousOn g2 (Ici 0)
  c3 : ContinuousOn g3 (Ici 0)
  c4 : ContinuousOn g4 (Ici 0)
  c5 : ContinuousOn g5 (Ici 0)
  d0 : ∀ x, 0 < x → HasDerivAt g (g1 x) x
  d1 : ∀ x, 0 < x → HasDerivAt g1 (g2 x) x
  d2 : ∀ x, 0 < x → HasDerivAt g2 (g3 x) x
  d3 : ∀ x, 0 < x → HasDerivAt g3 (g4 x) x
  d4 : ∀ x, 0 < x → HasDerivAt g4 (g5 x) x

variable {g g1 g2 g3 g4 g5 : ℝ → ℝ}

theorem shift_cont {P : ℝ → ℝ} (hP : Continuous P) (n : ℝ) :
    Continuous fun x => P (x - n) := hP.comp (continuous_id.sub continuous_const)

theorem P1_cont : Continuous P1 := by unfold P1; fun_prop
theorem P2_cont : Continuous P2 := by unfold P2; fun_prop
theorem P3_cont : Continuous P3 := by unfold P3; fun_prop
theorem P4_cont : Continuous P4 := by unfold P4; fun_prop
theorem P5_cont : Continuous P5 := by unfold P5; fun_prop

theorem Icc_sub_Ici (n : ℕ) : Icc (n : ℝ) (n + 1) ⊆ Ici 0 :=
  fun x hx => le_trans (Nat.cast_nonneg n) hx.1

/-! ### One interval -/

theorem one_interval (H : Hyp g g1 g2 g3 g4 g5) (n : ℕ) :
    (∫ x in (n : ℝ)..(n + 1), g x) + (∫ x in (n : ℝ)..(n + 1), g5 x * P5 (x - n)) =
      (g n + g (n + 1)) / 2 - (g1 (n + 1) - g1 n) / 12 + (g3 (n + 1) - g3 n) / 720 := by
  set Φ : ℝ → ℝ := fun x => g x * P1 (x - n) - g1 x * P2 (x - n) + g2 x * P3 (x - n)
    - g3 x * P4 (x - n) + g4 x * P5 (x - n) with hΦ
  have hsub := Icc_sub_Ici n
  have hle : (n : ℝ) ≤ n + 1 := by linarith
  have hcont : ContinuousOn Φ (Icc (n : ℝ) (n + 1)) := by
    have k1 := (shift_cont P1_cont n).continuousOn (s := Icc (n : ℝ) (n + 1))
    have k2 := (shift_cont P2_cont n).continuousOn (s := Icc (n : ℝ) (n + 1))
    have k3 := (shift_cont P3_cont n).continuousOn (s := Icc (n : ℝ) (n + 1))
    have k4 := (shift_cont P4_cont n).continuousOn (s := Icc (n : ℝ) (n + 1))
    have k5 := (shift_cont P5_cont n).continuousOn (s := Icc (n : ℝ) (n + 1))
    exact ((((H.c0.mono hsub).mul k1).sub ((H.c1.mono hsub).mul k2)).add
      ((H.c2.mono hsub).mul k3)).sub ((H.c3.mono hsub).mul k4) |>.add ((H.c4.mono hsub).mul k5)
  have hderiv : ∀ x ∈ Ioo (n : ℝ) (n + 1), HasDerivAt Φ (g x + g5 x * P5 (x - n)) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg n) hx.1
    have s := (hasDerivAt_id x).sub_const (n : ℝ)
    have e1 := (hasDerivAt_P1 (x - n)).comp x s
    have e2 := (hasDerivAt_P2 (x - n)).comp x s
    have e3 := (hasDerivAt_P3 (x - n)).comp x s
    have e4 := (hasDerivAt_P4 (x - n)).comp x s
    have e5 := (hasDerivAt_P5 (x - n)).comp x s
    have := (((((H.d0 x hx0).mul e1).sub ((H.d1 x hx0).mul e2)).add
      ((H.d2 x hx0).mul e3)).sub ((H.d3 x hx0).mul e4)).add ((H.d4 x hx0).mul e5)
    convert this using 1
    · rfl
    · simp only [Function.comp, id, mul_one]
      ring
  have hint : IntervalIntegrable (fun x => g x + g5 x * P5 (x - n)) volume (n : ℝ) (n + 1) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hle]
    exact (H.c0.mono hsub).add ((H.c5.mono hsub).mul (shift_cont P5_cont n).continuousOn)
  have hftc := integral_eq_sub_of_hasDerivAt_of_le hle hcont hderiv hint
  have hg : IntervalIntegrable g volume (n : ℝ) (n + 1) := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hle]; exact H.c0.mono hsub
  have hg5 : IntervalIntegrable (fun x => g5 x * P5 (x - n)) volume (n : ℝ) (n + 1) := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hle]
    exact (H.c5.mono hsub).mul (shift_cont P5_cont n).continuousOn
  rw [← integral_add hg hg5, hftc]
  simp only [hΦ, add_sub_cancel_left, sub_self, P1, P2, P3, P4, P5]
  ring

/-! ### Summing over intervals -/

/-- The remainder after `N` intervals. -/
noncomputable def R (g5 : ℝ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, ∫ x in (n : ℝ)..(n + 1), g5 x * P5 (x - n)

theorem summed (H : Hyp g g1 g2 g3 g4 g5) (N : ℕ) :
    (∫ x in (0 : ℝ)..N, g x) + R g5 N =
      ∑ n ∈ Finset.range N, g n + (g N - g 0) / 2 - (g1 N - g1 0) / 12
        + (g3 N - g3 0) / 720 := by
  induction N with
  | zero => simp [R]
  | succ N ih =>
    have hle : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hg1 : IntervalIntegrable g volume (0 : ℝ) N := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hle]
      exact H.c0.mono Icc_subset_Ici_self
    have hg2 : IntervalIntegrable g volume (N : ℝ) (N + 1) := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by linarith)]
      exact H.c0.mono (Icc_sub_Ici N)
    have hstep := one_interval H N
    push_cast
    rw [← integral_add_adjacent_intervals hg1 hg2, R, Finset.sum_range_succ,
      Finset.sum_range_succ]
    rw [R] at ih
    linarith

theorem abs_R_le (H : Hyp g g1 g2 g3 g4 g5) (hint5 : IntegrableOn g5 (Ioi 0)) (N : ℕ) :
    |R g5 N| ≤ ∫ x in Ioi 0, |g5 x| := by
  have step : ∀ n : ℕ,
      |∫ x in (n : ℝ)..(n + 1), g5 x * P5 (x - n)| ≤ ∫ x in (n : ℝ)..(n + 1), |g5 x| := by
    intro n
    have hle : (n : ℝ) ≤ n + 1 := by linarith
    refine (abs_integral_le_integral_abs hle).trans ?_
    apply integral_mono_on hle
    · apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hle]
      exact ((H.c5.mono (Icc_sub_Ici n)).mul (shift_cont P5_cont n).continuousOn).abs
    · apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hle]
      exact (H.c5.mono (Icc_sub_Ici n)).abs
    · intro x hx
      rw [abs_mul]
      have := abs_P5_le (x := x - n) (by linarith [hx.1]) (by linarith [hx.2])
      exact mul_le_of_le_one_right (abs_nonneg _) this
  have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, ∫ x in (n : ℝ)..(n + 1), |g5 x| =
      ∫ x in (0 : ℝ)..N, |g5 x| := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      apply integral_add_adjacent_intervals
      · apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (Nat.cast_nonneg N)]
        exact (H.c5.mono Icc_subset_Ici_self).abs
      · apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le (by linarith)]
        exact (H.c5.mono (Icc_sub_Ici N)).abs
  calc |R g5 N| ≤ ∑ n ∈ Finset.range N, |∫ x in (n : ℝ)..(n + 1), g5 x * P5 (x - n)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range N, ∫ x in (n : ℝ)..(n + 1), |g5 x| :=
        Finset.sum_le_sum fun n _ => step n
    _ = ∫ x in (0 : ℝ)..N, |g5 x| := hsum N
    _ = ∫ x in Ioc (0 : ℝ) N, |g5 x| := integral_of_le (Nat.cast_nonneg N)
    _ ≤ ∫ x in Ioi 0, |g5 x| := by
        apply setIntegral_mono_set hint5.abs
        · exact Eventually.of_forall fun x => abs_nonneg _
        · exact Eventually.of_forall Ioc_subset_Ioi_self

/-! ### The formula -/

/-- **Euler–Maclaurin formula** with explicit remainder bound. -/
theorem euler_maclaurin (H : Hyp g g1 g2 g3 g4 g5) (hsum : Summable fun n : ℕ => g n)
    (hint : IntegrableOn g (Ioi 0)) (hint5 : IntegrableOn g5 (Ioi 0))
    (hl0 : Tendsto g atTop (𝓝 0)) (hl1 : Tendsto g1 atTop (𝓝 0))
    (hl3 : Tendsto g3 atTop (𝓝 0)) :
    |(∑' n : ℕ, g n) - g 0 / 2 - (∫ x in Ioi 0, g x) - (-g1 0 / 12 + g3 0 / 720)| ≤
      ∫ x in Ioi 0, |g5 x| := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hE : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, g n + (g N - g 0) / 2
      - (g1 N - g1 0) / 12 + (g3 N - g3 0) / 720 - ∫ x in (0 : ℝ)..N, g x) atTop
      (𝓝 ((∑' n : ℕ, g n) + (0 - g 0) / 2 - (0 - g1 0) / 12 + (0 - g3 0) / 720
        - ∫ x in Ioi 0, g x)) := by
    refine ((((hsum.hasSum.tendsto_sum_nat.add (((hl0.comp hN).sub_const (g 0)).div_const 2)).sub
      (((hl1.comp hN).sub_const (g1 0)).div_const 12)).add
      (((hl3.comp hN).sub_const (g3 0)).div_const 720)).sub
      (intervalIntegral_tendsto_integral_Ioi 0 hint hN))
  have hbound : ∀ N : ℕ, |∑ n ∈ Finset.range N, g n + (g N - g 0) / 2
      - (g1 N - g1 0) / 12 + (g3 N - g3 0) / 720 - ∫ x in (0 : ℝ)..N, g x| ≤
      ∫ x in Ioi 0, |g5 x| := by
    intro N
    have := summed H N
    have h2 : ∑ n ∈ Finset.range N, g n + (g N - g 0) / 2 - (g1 N - g1 0) / 12
        + (g3 N - g3 0) / 720 - ∫ x in (0 : ℝ)..N, g x = R g5 N := by linarith
    rw [h2]
    exact abs_R_le H hint5 N
  have := le_of_tendsto' ((continuous_abs.tendsto _).comp hE) hbound
  convert this using 2
  ring

end StringTheory.EulerMaclaurin
