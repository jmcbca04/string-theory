# string-theory

Machine-checked proofs, in [Lean 4](https://lean-lang.org/) with
[Mathlib](https://github.com/leanprover-community/mathlib4), of some well-known results in
theoretical physics:

- **Critical dimensions.** The zero-point energy condition forces D = 26 for the bosonic string
  and D = 10 for the superstring.
- **The Casimir effect.** Two perfectly conducting plates attract with pressure −π²ħc/(240a⁴),
  derived with a physical cutoff and shown not to depend on which cutoff is used.
- **Buchdahl's theorem.** No static fluid star whose density never increases outward can have
  2GM/(Rc²) ≥ 8/9, and that bound is the best possible.
- **Hot matter.** The Stefan–Boltzmann law for glowing objects, and the bag-model estimate of the
  temperature at which nuclear matter melts into a quark–gluon plasma.

These are known results, not solutions to open problems. Lean checks that the mathematics follows
from the stated assumptions. It can't check that the assumptions describe nature, so each section
below says what was assumed.

## Simplified explanation

**What is Lean?** Imagine a math teacher who never gets tired and never lets you skip a step. If
even one step is wrong or missing, Lean says no. Everything in this repo got a yes.

**Why 26 dimensions?** You can move left–right, forward–back and up–down. Add time, and that makes
4 dimensions. String theory is an idea that everything is made of tiny wiggling strings. The
wiggles have energy, and how much depends on how many directions there are to wiggle in. The theory
only works if that energy comes out to one exact number. We proved that for the simplest strings,
that happens only with 26 dimensions. For a fancier kind, called superstrings, it's 10. Nobody
knows yet whether real life is made of strings.

**Can empty space push things?** Yes! Even empty space has tiny jiggles in it, a bit like ripples
on a pond. Put two metal plates very, very close together, and only some ripples fit between them.
That makes a tiny force pulling the plates together. Scientists have measured it in real
experiments. Adding up all the ripples gives infinity, which is no help. So we turned down the
tiniest ripples, compared "with plates" to "without plates," and then slowly turned the ripples
back up. The infinities canceled and left an ordinary number. We also proved that you get the same
number for many different ways of turning the ripples down.

**How squished can a star be?** Gravity tries to crush a star, and the star pushes back. If you
squeezed a star small enough, it would become a black hole. We proved that a calm, round star that
gets no denser as you go outward always has to stay more than 1⅛ times as wide as the black hole
it would turn into. Any smaller, and nothing could hold it up, no matter what it's made of. We also
proved that stars in the math can get as close to that limit as you like, so the rule can't be made
any stricter.

**How hot before matter melts?** Protons and neutrons are tiny bags with even tinier pieces inside,
called quarks, and the bags never let the quarks out. But if you make things incredibly hot, over
100,000 times hotter than the middle of the Sun, the bags melt and the quarks swim around in a hot
soup. The whole universe was soup like this just after the Big Bang. We used a simple picture: the
soup pushes out, and ordinary matter pushes back. We proved there is exactly one temperature where
the two pushes tie. Hotter than that, the soup wins. To get the actual number, you have to plug in
how strong the bags are, and that comes from experiments. Along the way, we also proved the rule
for how much hot things glow: twice as hot means 16 times as much glow.

**Did we discover these things?** No. Scientists worked them out long ago. We got a very picky
computer to check the math. It can't check whether the starting ideas match the real world. That's
what experiments are for.

## Results

### String theory critical dimensions

| Theorem | Statement | File |
|---|---|---|
| `riemannZeta_neg_one` | ζ(−1) = −1/12 | [CriticalDimension](StringTheory/CriticalDimension.lean) |
| `critical_dimension` | (D−2)/2 · ζ(−1) = −1 ⇔ D = 26 | [CriticalDimension](StringTheory/CriticalDimension.lean) |
| `hurwitzZeta_half_neg_one` | ζ(−1, ½) = 1/24 | [SuperstringDimension](StringTheory/SuperstringDimension.lean) |
| `superstring_critical_dimension` | NS zero-point energy = −½ ⇔ D = 10 | [SuperstringDimension](StringTheory/SuperstringDimension.lean) |

**Assumed:** the light-cone zero-point energy formulas, zeta regularization of their divergent
sums, and the values −1 and −½ that Lorentz invariance requires. Neither string is quantized in
Lean.

### The Casimir effect

Here the divergent sums are not assigned a value by zeta regularization. High frequencies are
suppressed by a cutoff ε, the energy of empty space is subtracted, and the limit ε → 0⁺ is proved
to exist.

| Theorem | Statement | File |
|---|---|---|
| `cutoff_sum_tendsto_zeta` | The cutoff version of 1 + 2 + 3 + ⋯, minus its divergent part, tends to ζ(−1) | [Casimir](StringTheory/Casimir.lean) |
| `casimir_1d` | Energy in one dimension → −πħc/(24a) | [Casimir](StringTheory/Casimir.lean) |
| `casimir_3d` | Energy per unit area between plates → −π²ħc/(720a³) | [Casimir](StringTheory/Casimir.lean) |
| `casimir_pressure`, `casimir_attractive`, `casimir_scaling` | Pressure −π²ħc/(240a⁴), which is attractive and scales as 1/a⁴ | [Casimir](StringTheory/Casimir.lean) |
| `casimir_cutoff_independent` | The same 3D limit for every cutoff function in the class `CutoffFn` | [CasimirGeneral](StringTheory/CasimirGeneral.lean) |
| `casimir_error_bound` | An explicit error bound, proportional to ε | [CasimirGeneral](StringTheory/CasimirGeneral.lean) |

`CutoffFn` covers cutoffs χ with χ(0) = 1 that are four times continuously differentiable and,
along with those derivatives, decay at least as fast as (1+u)⁻⁸. The exponential cutoff is proved
to be one of them.

**Assumed:** the mode frequencies between ideal, perfectly conducting plates at zero temperature,
and a zero-point energy of ½ħω per mode. Real materials are not modeled.

### Buchdahl's theorem

| Theorem | Statement (units G = c = 1) | File |
|---|---|---|
| `buchdahl` | 2M/R < 8/9 for every `StaticStar`, whatever its equation of state | [Buchdahl](StringTheory/Buchdahl.lean) |
| `surface_redshift_lt_two` | The surface redshift is less than 2 | [Buchdahl](StringTheory/Buchdahl.lean) |
| `buchdahl_sharp` | Every compactness 0 ≤ 2M/R < 8/9 is reached by Schwarzschild's uniform-density star | [Buchdahl](StringTheory/Buchdahl.lean) |
| `buchdahl_iff` | A compactness c ≥ 0 is possible ⇔ c < 8/9 | [Buchdahl](StringTheory/Buchdahl.lean) |

**Assumed:** the Tolman–Oppenheimer–Volkoff equations, which are not derived from Einstein's
equations here. The structure `StaticStar` lists the remaining hypotheses: density that never
increases outward, continuity up to the center, no horizon, zero pressure at the surface, and
matching to the exterior Schwarzschild metric.

### Hot matter: the Stefan–Boltzmann law and quark–gluon plasma

| Theorem | Statement | File |
|---|---|---|
| `integral_bose`, `integral_fermi` | ∫₀^∞ x³/(eˣ−1) dx = π⁴/15 and ∫₀^∞ x³/(eˣ+1) dx = 7π⁴/120 | [ThermalIntegrals](StringTheory/ThermalIntegrals.lean) |
| `boseEnergy_eq_three_mul`, `fermiEnergy_eq_three_mul` | Energy density = 3 × pressure for massless particles | [StefanBoltzmann](StringTheory/StefanBoltzmann.lean) |
| `stefan_boltzmann` | A black body radiates σT⁴ per unit area, with σ = π²k_B⁴/(60ħ³c²) | [StefanBoltzmann](StringTheory/StefanBoltzmann.lean) |
| `stefanBoltzmann_SI` | 5.6703 × 10⁻⁸ < σ < 5.6704 × 10⁻⁸ W m⁻² K⁻⁴ | [StefanBoltzmann](StringTheory/StefanBoltzmann.lean) |
| `coexistence_iff` | Plasma and pion gas have equal pressure ⇔ T = T_c = (90B/(34π²))^¼ | [Deconfinement](StringTheory/Deconfinement.lean) |
| `plasma_favoured_iff`, `pion_favoured_iff` | The plasma has the higher pressure above T_c, and the pion gas below it | [Deconfinement](StringTheory/Deconfinement.lean) |
| `latent_heat` | The energy density jumps by exactly 4B at T_c | [Deconfinement](StringTheory/Deconfinement.lean) |
| `criticalTemperature_200`, `criticalTemperature_215` | B^¼ = 200 MeV gives T_c between 143 and 144 MeV, and 215 MeV gives 154 to 155 MeV | [Deconfinement](StringTheory/Deconfinement.lean) |

**Assumed:** the Bose–Einstein and Fermi–Dirac formulas, isotropic black-body radiation, and the bag
model with two massless quark flavors and no interactions. The bag constant B is fitted to data, so
T_c is an estimate, not a first-principles prediction. The model also gives a sudden transition,
whereas lattice QCD finds a smooth crossover near 155 MeV at zero baryon density.

### Supporting mathematics

| Theorem | Statement | File |
|---|---|---|
| `euler_maclaurin` | Euler–Maclaurin summation on [0, ∞) through the third-derivative term, with an explicit remainder bound | [EulerMaclaurin](StringTheory/EulerMaclaurin.lean) |
| `integral_radial_fin_two`, `integral_radial_fin_three` | ∫ over ℝ² of G(‖k‖) = 2π ∫₀^∞ r G(r) dr, and ∫ over ℝ³ = 4π ∫₀^∞ r² G(r) dr | [Radial](StringTheory/Radial.lean) |
| `tendsto_cutoff_1d`, `tendsto_cutoff_3d` | The limits −1/12 and −1/360 behind the exponential-cutoff Casimir results | [CutoffLimits](StringTheory/CutoffLimits.lean) |

## Checking the proofs

Install [elan](https://github.com/leanprover/elan), the Lean version manager, then run this from
the repository root:

```bash
lake exe cache get   # download prebuilt Mathlib
lake build
```

The Lean and Mathlib versions are pinned (v4.38.0-rc1). A successful build means Lean has accepted
every proof. No file uses `sorry`, Lean's placeholder for a missing proof.

To see which axioms a theorem depends on, save this as `Check.lean` and run
`lake env lean Check.lean`:

```lean
import StringTheory

#print axioms StringTheory.critical_dimension
#print axioms StringTheory.superstring_critical_dimension
#print axioms StringTheory.Casimir.casimir_3d
#print axioms StringTheory.CasimirGeneral.casimir_cutoff_independent
#print axioms StringTheory.Buchdahl.buchdahl_iff
#print axioms StringTheory.Thermal.stefan_boltzmann
#print axioms StringTheory.Deconfinement.coexistence_iff
```

Each one should list only Lean's standard axioms: `propext`, `Classical.choice` and `Quot.sound`.

## References

- H. B. G. Casimir, *On the attraction between two perfectly conducting plates*, Proc. K. Ned.
  Akad. Wet. 51 (1948) 793.
- H. A. Buchdahl, *General relativistic fluid spheres*, Phys. Rev. 116 (1959) 1027.

## AI assistance

The Lean proofs and this README were written with [Claude Code](https://claude.com/claude-code),
Anthropic's AI coding assistant. Lean checks every proof, whoever wrote it. The definitions and
assumptions are what deserve a human reader's attention.

## License

[Apache License 2.0](LICENSE)
