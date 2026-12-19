import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import StringTheory.CriticalDimension

/-!
# The critical dimension of the superstring: D = 10

## Physics background

The RNS superstring in light-cone gauge has, for each of the `D - 2`
transverse directions, one boson `Xⁱ` and one worldsheet fermion `ψⁱ`.

* Each **bosonic** mode `n = 1, 2, 3, …` contributes zero-point energy `+n/2`,
  exactly as for the bosonic string (`StringTheory.CriticalDimension`).
* Each **fermionic** mode `r` contributes `-r/2`: fermions fill the Dirac sea,
  so their zero-point energy has the opposite sign.

How the fermions are moded depends on the sector:

* **Neveu–Schwarz (NS)**, antiperiodic fermions: `r = ½, 3/2, 5/2, …`.
  The divergent sum `Σ (n + ½)` is regularized as the Hurwitz zeta value
  `ζ(-1, ½) = 1/24`, where `ζ(s, a) = Σₙ (n + a)⁻ˢ`.
* **Ramond (R)**, periodic fermions: `r = 1, 2, 3, …`, regularized as
  `ζ(-1) = -1/12`, the same as the bosons.

In the NS sector the first excited state `ψ₋½ⁱ |0⟩` is a vector with `D - 2`
components, so (as in the bosonic case) Lorentz invariance forces it to be
massless. With `α' M² = N + E₀` and `N = ½` this means `E₀ = -½`.

We prove:

* `E₀(NS) = -(D - 2)/16`, so `E₀(NS) = -½ ↔ D = 10`;
* `E₀(R) = 0` in every dimension: the boson and fermion contributions cancel
  exactly, as worldsheet supersymmetry requires.

## What is and isn't verified

* Verified by Lean: `ζ(-1, ½) = 1/24` (from Mathlib's Hurwitz zeta function and
  Bernoulli polynomials, via `B₂(½) = -1/12`), `ζ(-1) = -1/12`, and the algebra
  giving `D = 10` and the Ramond cancellation.
* Taken as input (physics, not proved here): that the regularized sums are the
  right zero-point energies, the sign of the fermion contribution, and that the
  level-½ NS vector must be massless.
-/

open Complex HurwitzZeta

namespace StringTheory

/-- The second Bernoulli polynomial at `½`: `B₂(½) = ¼ - ½ + ⅙ = -1/12`. -/
theorem bernoulli_two_eval_half :
    ((Polynomial.bernoulli 2).map (algebraMap ℚ ℂ)).eval ((1 / 2 : ℝ) : ℂ) = -1 / 12 := by
  simp [Polynomial.bernoulli_def, Finset.sum_range_succ, bernoulli_one, bernoulli_two]
  norm_num

/-- The Hurwitz zeta value `ζ(-1, ½) = 1/24`: the regularized value of
`½ + 3/2 + 5/2 + ⋯`. -/
theorem hurwitzZeta_half_neg_one :
    hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) (-1) = 1 / 24 := by
  have h := hurwitzZeta_neg_nat (k := 1) one_ne_zero (x := 1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [Nat.cast_one] at h
  rw [h, show (1 : ℕ) + 1 = 2 from rfl, bernoulli_two_eval_half]
  norm_num

/-- Zero-point energy of the NS sector: `D - 2` transverse bosons with integer
modes, minus `D - 2` transverse fermions with half-integer modes. -/
noncomputable def nsZeroPointEnergy (D : ℂ) : ℂ :=
  (D - 2) / 2 * riemannZeta (-1) - (D - 2) / 2 * hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) (-1)

/-- Zero-point energy of the Ramond sector: the fermions are integer-moded, like
the bosons. -/
noncomputable def rZeroPointEnergy (D : ℂ) : ℂ :=
  (D - 2) / 2 * riemannZeta (-1) - (D - 2) / 2 * riemannZeta (-1)

/-- The NS zero-point energy is `-(D - 2)/24 - (D - 2)/48 = -(D - 2)/16`. -/
theorem nsZeroPointEnergy_eq (D : ℂ) : nsZeroPointEnergy D = -(D - 2) / 16 := by
  rw [nsZeroPointEnergy, riemannZeta_neg_one, hurwitzZeta_half_neg_one]
  ring

/-- **Superstring critical dimension.** The NS vector at level `½` is massless
(`E₀ = -½`) exactly when spacetime has 10 dimensions. -/
theorem superstring_critical_dimension (D : ℂ) : nsZeroPointEnergy D = -1 / 2 ↔ D = 10 := by
  rw [nsZeroPointEnergy_eq]
  constructor
  · intro h
    linear_combination (-16 : ℂ) * h
  · rintro rfl
    norm_num

/-- The same statement for a natural-number dimension. -/
theorem superstring_critical_dimension_nat (D : ℕ) :
    nsZeroPointEnergy D = -1 / 2 ↔ D = 10 := by
  rw [superstring_critical_dimension]
  exact_mod_cast Iff.rfl

/-- **Ramond cancellation.** In the Ramond sector the boson and fermion zero-point
energies cancel in every dimension, so the Ramond ground state is massless. -/
theorem rZeroPointEnergy_eq_zero (D : ℂ) : rZeroPointEnergy D = 0 := by
  rw [rZeroPointEnergy, sub_self]

end StringTheory
