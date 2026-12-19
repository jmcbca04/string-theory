import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# The critical dimension of the bosonic string: D = 26

## Physics background

Quantize the bosonic string in light-cone gauge. Only the `D - 2` transverse
directions carry physical oscillators. Each oscillator mode `n = 1, 2, 3, …`
behaves like a harmonic oscillator with frequency `n`, contributing zero-point
energy `n / 2`. The total zero-point energy is therefore

    E₀ = (D - 2) / 2 · (1 + 2 + 3 + ⋯).

The sum diverges. The standard physical step is to replace it with its
zeta-regularized value `ζ(-1) = -1/12`. (Mathematically this is the value of
the analytic continuation of `ζ(s) = Σ n⁻ˢ` at `s = -1`; the *identification*
of the divergent sum with this value is a physics assumption, which we encode
in the definition `zeroPointEnergy` below rather than prove.)

The open-string mass formula is `α' M² = N + E₀`, where `N` is the oscillator
level. At level `N = 1` the state `α₋₁ⁱ |0⟩` is a vector with only `D - 2`
components. A massive vector needs `D - 1` components to fill out a
representation of the little group `SO(D - 1)`, so Lorentz invariance forces
this state to be massless: `1 + E₀ = 0`, i.e. `E₀ = -1`.

We prove: `E₀ = -1 ↔ D = 26`.

## What is and isn't verified

* Verified by Lean: `ζ(-1) = -1/12` (from Mathlib's analytic continuation of
  `ζ` and Bernoulli numbers), and the algebra giving `D = 26`.
* Taken as input (physics, not proved here): that the regularized sum is the
  right zero-point energy, and that the level-1 vector must be massless.
-/

open Complex

namespace StringTheory

/-- The value of the Riemann zeta function at `-1`: `ζ(-1) = -1/12`.
This is the "1 + 2 + 3 + ⋯ = -1/12" of physics folklore. -/
theorem riemannZeta_neg_one : riemannZeta (-1) = -1 / 12 := by
  have h := riemannZeta_neg_nat_eq_bernoulli' 1
  simp only [Nat.cast_one] at h
  rw [h, show (1 : ℕ) + 1 = 2 from rfl, bernoulli'_two]
  norm_num

/-- Light-cone zero-point energy of the open bosonic string in `D` spacetime
dimensions: `(D - 2)` transverse directions, each contributing `½ Σ n`, with the
divergent sum `Σ n` replaced by `ζ(-1)`. -/
noncomputable def zeroPointEnergy (D : ℂ) : ℂ :=
  (D - 2) / 2 * riemannZeta (-1)

/-- The zero-point energy works out to `-(D - 2) / 24`. -/
theorem zeroPointEnergy_eq (D : ℂ) : zeroPointEnergy D = -(D - 2) / 24 := by
  rw [zeroPointEnergy, riemannZeta_neg_one]
  ring

/-- **Critical dimension.** The level-1 vector is massless (`E₀ = -1`) exactly
when spacetime has 26 dimensions. -/
theorem critical_dimension (D : ℂ) : zeroPointEnergy D = -1 ↔ D = 26 := by
  rw [zeroPointEnergy_eq]
  constructor
  · intro h
    linear_combination (-24 : ℂ) * h
  · rintro rfl
    norm_num

/-- The same statement for a natural-number dimension. -/
theorem critical_dimension_nat (D : ℕ) : zeroPointEnergy D = -1 ↔ D = 26 := by
  rw [critical_dimension]
  exact_mod_cast Iff.rfl

end StringTheory
