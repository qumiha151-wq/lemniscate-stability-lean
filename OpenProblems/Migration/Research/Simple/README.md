# Cubic drift in closed elastic migration

[中文导读](README.zh.md) · [Research draft](Simple.tex) · [Chinese typesetting source](Guide.zh.tex) · [Theorem list](../../Migration/Drift/Theorem.lean) · [Audit record](verification.json)

The draft gives an analytic construction starting from an embedded loop with a projected gap arbitrarily large in units of initial length. Its main geometric conclusion remains under review. The Lean development below concerns the cubic mechanism and its optimal redistribution. The [distance and curvature estimates](../Stress/README.md) used in Section 7 have a separate proof from the geometric free flow equation.

## Checked statements

* [Cell.factor_two](../../Migration/Drift/Law.lean) proves $P_3=-2Q_3$ from the heat, biharmonic and density coefficient equations. It includes spatial integration by parts, the improper time integrals, differentiation and the trace at zero. The quantification is over all fields satisfying the displayed hypotheses in the Cell structure, without a frequency cutoff.
* [Profile.realization](../../Migration/Drift/Profile.lean) constructs these fields for arbitrary finite sums of real modes with positive integer frequencies, independent phases and repeated frequencies permitted.
* [Profile.Q_formula and Profile.sharp_range](../../Migration/Drift/Spectrum.lean) give the resonant triple formula and sharp phase bounds. The two-frequency example is computed exactly.
* [Cell.best and Cell.unique](../../Migration/Drift/Redistribution.lean) prove that the unique optimal continuous zero-mean shift is half of the early coefficient times the difference between the mean envelope and its local value. The last lemma transfers uniform error estimates to a strict positive lower bound.

## Reproduction

Run these commands inside the Migration project. The checkout pins Lean 4.33.1 and mathlib. For the standalone archive the same working directory contains the Lake files.

```sh
python Research/Simple/verify_sources.py
lake exe cache get
lake build Migration.Drift.AxiomAudit
```

The [source checker](verify_sources.py) checks hashes, direct project imports, the reachable file set and build configuration. The Lake command checks the proofs. The recorded run built the ten project modules in a fresh object directory with the mathlib cache. It reported no errors or warnings. All 37 selected declarations have standard axiom reports. [AxiomAudit](../../Migration/Drift/AxiomAudit.lean) checks all 403 declarations in the namespace against `propext`, `Classical.choice` and `Quot.sound`.

Typeset the paper and the five-page guide with XeLaTeX, twice on each file. The guide uses Fandol fonts.

## Stationary wave in Section 8

A [regular change of phase](../StationaryWave/README.zh.md) constructs the carrier. [Lean](../../Migration/Carrier/StationaryWave.lean) verifies unit speed, the free stationary equation, injectivity, zero total turning and strict horizontal advance per period.

The [periodic Jacobi form has index one](../CellIndex/README.zh.md). A direct square completion proves nonnegativity under one constraint, and the curvature itself gives a strictly negative trial field.

The [Jacobi equation reduces to quadratures](../JacobiModes/README.zh.md). The four similarity fields exhaust its kernel on the line. Only translations are periodic.

The [periodic inverse](../PeriodicInverse/README.zh.md) gives the two solvability conditions, a unique orthogonal solution, and a gain of four derivatives in the cell variable.

The [quantitative spectral gap](../BlochGap/README.zh.md) follows by taking two period differences. It bounds the modulus of every classical eigenvalue below by a constant times the squared distance of the multiplier from one, with a separate positive bound on the periodic translation complement.

The [negative periodic eigenfunction](../GroundMode/README.zh.md) is obtained by maximizing the inverse Rayleigh quotient with a sign constraint. Index one forces uniform convergence and fixes the eigenfunction up to scale.

The [first derivative of angular width](../AngleSide/README.zh.md) equals the jump of the derivative of the normal displacement at the two inflections. This selects the side of smaller width on the actual immersed graph.

The [geometric bending Hessian](../GraphEnergy/README.zh.md) is the periodic Jacobi form. The oriented negative mode decreases both the energy and the angle width.

The [stationary barrier](../EnergyBarrier/README.zh.md) holds for arbitrary positive speeds and is attained by the carrier. A subcritical path of fixed displacement stays uniformly below a half turn if its width is continuous and its energy stays below its initial bound.

A [single multiplier over the full period](../Straightening/README.zh.md) gives the dissipation bound even with arbitrarily many curvature zeros, and yields quantitative straightening under the energy law.

The [cell evolution theorem](../FrozenStress/README.zh.md) derives dissipation and all four limits from the normal velocity on a given global regular family, with arbitrary tangential velocity.

The [geometric force linearizes to the same Jacobi operator](../GraphLinearization/README.zh.md). Matching just the initial positions of a parameterized graph suffices to apply the straightening criterion to a given global motion.

## Scope

The passage from nonlinear solutions to their Taylor coefficients, the moving inverse, the application of the distance test to the caps and the sheet comparison, and the long-time realization by a single geometric flow are analytic arguments in the manuscript. They are outside this Lean check. The separate linear inverse is in [Migration.Density](https://github.com/qumiha151-wq/lemniscate-stability-lean/tree/research/remaining-open-problems/OpenProblems/Migration/Research/Density). The earlier computer-assisted zero-turning example is independent of this draft.
