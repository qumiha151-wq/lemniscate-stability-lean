# Analytic migration from an embedded loop

[中文导读](README.zh.md) · [Research draft](Simple.tex) · [Chinese typesetting source](Guide.zh.tex) · [Free-flow audit](../EmbeddedMigration/verification.json) · [Penalty audit](../../../PenalizedMigration/Research/EmbeddedPenalty/verification.json)

For each prescribed initial length and each finite gap, [embedded_gap](../../Migration/Carrier/WeightedOval/EmbeddedMigration.lean) constructs a smooth free elastic evolution from an embedded loop above the line to a curve below it. The vertical gap exceeds the prescribed value. Only the initial loop is required to be embedded. The [proof guide](../EmbeddedMigration/README.zh.md) and [Lean audit](../EmbeddedMigration/verification.json) cover the analytic proof, including a direct weighted comparison in Section 7.

| Question | Lean statement |
| --- | --- |
| Can one prescribe nonzero signed turning and total length? | [§prescribed§](../../Migration/Carrier/WeightedOval/FreeMigration.lean) |
| How high is the lowest point of the ordinary loop? | [§uniform§ and §actual§](../../Migration/Carrier/MinimumHeight/ExactMinimum.lean) |
| How long does the realized flow stay embedded? | [§natural_family§](../../Migration/Carrier/Orientation/NaturalFamily.lean) gives a guaranteed interval and its asymptotic length. |
| Which coefficients share the same initial curve and time? | [§crossing§](../../../PenalizedMigration/PenalizedMigration/Carrier/EmbeddedPenalty.lean) covers every bounded interval of nonnegative coefficients. [§high_family§](../../../PenalizedMigration/PenalizedMigration/Carrier/PenaltyEnergy.lean) also prescribes a lower bound for the energy-length product. |

## Proof details

<details>
<summary>Cubic drift and its audit</summary>

## Cubic drift

* [Cell.factor_two](../../Migration/Drift/Law.lean) proves $P_3=-2Q_3$ from the heat, biharmonic and density coefficient equations. It includes spatial integration by parts, the improper time integrals, differentiation and the trace at zero. The quantification is over all fields satisfying the displayed hypotheses in the Cell structure, without a frequency cutoff.
* [Profile.realization](../../Migration/Drift/Profile.lean) constructs these fields for arbitrary finite sums of real modes with positive integer frequencies, independent phases and repeated frequencies permitted.
* [Profile.Q_formula and Profile.sharp_range](../../Migration/Drift/Spectrum.lean) give the resonant triple formula and sharp phase bounds. The two-frequency example is computed exactly.
* [Cell.best and Cell.unique](../../Migration/Drift/Redistribution.lean) prove that the unique optimal continuous zero-mean shift is half of the early coefficient times the difference between the mean envelope and its local value. The last lemma transfers uniform error estimates to a strict positive lower bound.

## Reproducing the cubic calculation

Run these commands inside the Migration project. The checkout pins Lean 4.33.1 and mathlib. For the standalone archive the same working directory contains the Lake files.

```sh
python Research/Simple/verify_sources.py
lake exe cache get
lake build Migration.Drift.AxiomAudit
```

The [source checker](verify_sources.py) checks hashes, direct project imports, the reachable file set and build configuration. The Lake command checks the proofs. The recorded run built the ten project modules in a fresh object directory with the mathlib cache. It reported no errors or warnings. All 37 selected declarations have standard axiom reports. [AxiomAudit](../../Migration/Drift/AxiomAudit.lean) checks all 403 declarations in the namespace against `propext`, `Classical.choice` and `Quot.sound`.

Typeset the paper and the five-page guide with XeLaTeX, twice on each file. The guide uses Fandol fonts.

</details>

<details>
<summary>Stationary cells, the long interval and the two comparisons</summary>

## The stationary cell in Section 8

The [complete index](WaveChecks.zh.md) links each theorem to its source and audit.

| Topic | Result |
| --- | --- |
| [Carrier](../StationaryWave/README.zh.md) | A regular phase variable gives a unit-speed stationary wave with strictly increasing horizontal coordinate. |
| [Jacobi equation](../JacobiModes/README.zh.md) | The first-order reduction identifies the kernel and gives a [periodic inverse](../PeriodicInverse/README.zh.md). |
| [Spectrum](../BlochGap/README.zh.md) | Two period differences yield a uniform gap away from the trivial multiplier. [Index one](../CellIndex/README.zh.md) gives a unique normalized [negative eigenfunction](../GroundMode/README.zh.md) once its sign is specified. |
| [Variation](../GraphEnergy/README.zh.md) | A normal perturbation lowers both [width](../AngleSide/README.zh.md) and bending energy. |
| [Barrier](../EnergyBarrier/README.zh.md) | Subcritical cells stay narrow and a [global multiplier](../Straightening/README.zh.md) controls dissipation. |
| [Straightening](../GraphLinearization/README.zh.md) | An existing global regular motion with the specified initial graph straightens under the [free normal law](../FrozenStress/README.zh.md). |

## Geometric consequences in Section 13

The [uniform embedding criterion](../PhaseEmbedding/README.zh.md) gives a positive chord ratio on the full phase interval from the position and slope estimates.

The [macroscopic length and energy limits](../InitialScaling/README.zh.md) follow from uniform derivative estimates. The proof gives a positive leading coefficient for the quadratic energy growth.

The [directional gap criterion](../GapTransfer/README.zh.md) transfers a strict limiting inequality to one common line for all large frequencies. Only the initial side needs a derivative estimate.

A [smooth restart](../SmoothRestart/README.zh.md) preserves the same line and terminal slice. Choosing the restart time separately at each frequency preserves the exact quadratic energy coefficient.

[Free-flow rescaling](../FreeScaling/README.zh.md) preserves the actual normal law and fixes any positive initial length once a strict example is available.

The [turning tangent theorem](../Turning/README.zh.md) gives rotation number 1 or −1 for every regular simple closed C¹ curve.

The [signed traversal theorem](../SignedCover/README.zh.md) prescribes any nonzero winding and length, given an embedded free example at the correspondingly larger gap ratio.

## Section 10 and its linear estimates

The [force identity](../ForceIdentity/README.zh.md) and [vector correction](../FirstCorrection/README.zh.md) yield [smooth error bounds](../SmoothRemainder/README.zh.md) for [closed approximate trajectories](../LongApproximation/README.zh.md) on the full time window.

The [translation projection](../TranslationProjection/README.zh.md) and [frozen normal variation](../FrozenVariation/README.zh.md) identify the two principal operators. The [coefficient estimate](../OperatorEstimate/README.zh.md) controls the difference of the full differentials.

The [low derivative estimate](../TranslationColumns/README.zh.md) saves an extra power of the step size on the first spatial derivative.

The [full horizontal differential](../MovingHorizontal/README.zh.md) includes all spatial and mixed derivatives of the lifted perturbation.

The [moving normal differential](../MovingVertical/README.zh.md) controls the Jacobi error by a smooth matrix acting on just six real inputs.

The [full physical linearization](../PhysicalLinearization/README.zh.md) returns to the original normal equation, retaining the terms caused by the nonzero approximate defect.

A [two-way coefficient estimate](../TwoWay/README.zh.md) uses radial decay and Bessel’s inequality without eigenvalue counting.

The [Jacobi system estimates](../JacobiSystem/README.zh.md) specialize the calculation to the carrier and include the periodic and separated Floquet gaps.

[Complete smooth eigenbases](../CompleteJacobi/README.zh.md) are constructed from a compact shifted inverse and Fourier localization, with no prior eigenfunction regularity assumption.

The [time kernel](../Propagator/README.zh.md) is reduced to a smooth compact family by a single change of parameter.

The [time solution operators](../CommonBounds/README.zh.md) act on genuine L¹ equivalence classes and agree with the continuous-data formulas.

The [frozen inverse for (10.8)](../FrozenInverse/README.zh.md) includes both time norms, integral-to-trace control, the periodic projection and the spectral endpoint conditions.

The [noncentral approximate right inverse](../HighInverse/README.zh.md) sums the exact residues without an auxiliary group width or cutoff. Its principal-operator error is bounded by a constant times the inverse period.

The [central cell estimate](../CenterInverse/README.zh.md) uses a reciprocal weight with constants fixed before the central width.

## Section 9 and the moving inverse

The [moving energy proof](../AdjointUniqueness/README.zh.md) of free-end adjoint uniqueness works directly in the original coordinates.

The [quadratic parametrix](../TrialEquation/README.zh.md) uses a single formula for all modes, including zero.

The [continuous free-end inverse](../ContinuousInverse/README.zh.md) solves the two-component equation in its diagonal principal frame.

The [joint inverse](../InverseEstimates/README.zh.md) proves all three estimates of (9.1) in the diagonal principal frame, including the continuous trace for integrable forcing.

The [moving-frame theorem](../OrthogonalSystem/README.zh.md) gives all three bounds in (9.1) for smooth periodic principal frames, including the orthogonal case. It uses smooth extensions of the coefficients and makes no claim about the minimal finite regularity.

The [physical reduction](../TranslationSource/README.zh.md) recovers the full translation profile and identifies the powers of the cell size in every excess derivative.

The [all-frequency parametrix](../PhysicalParametrix/README.zh.md) bounds the principal residual by a constant times the central width plus a width-dependent constant divided by the number of periods. Both time norms use the same displacement and velocity.

The [moving-cell coefficient inverse](../MovingCellInverse/README.zh.md) includes all four groups of remainder coefficients and uses the same regular phase as the quadratic defect estimate.

The [geometric right inverse](../GeometricInverse/README.zh.md) differentiates the original normalized normal defect along the constructed periodic direction with only the spatial and temporal derivatives supplied by the estimates.

## Nonlinear construction on the long period

The [polynomial normal equation](../PolynomialDefect/README.zh.md) has the same zeros near the background, and preserves its value and derivative even when the initial defect is nonzero.

The [exact periodic background](../ExactBackground/README.zh.md) solves the nonlinear geometric normal equation for all sufficiently large periods, given a regular smooth phase on a slightly longer interval. The directional release and the subsequent evolution require additional arguments.

The [geometry of the exact background](../HistoryGeometry/README.zh.md) gives uniform simplicity on a compact simple phase history, or simplicity at just one chosen observation. The normalized lengths converge to the phase length divided by the carrier drift.

## Section 12 and the departure from the stationary cell

The [ancient cell solution](../AncientCell/README.zh.md) solves the geometric normal equation on the whole negative time axis. Its displacement, four spatial derivatives and time derivative have a uniform quadratic remainder.

The [prescribed terminal projection](../PrescribedExit/README.zh.md) uses the local inverse of a signed square root. It gives the exact projection, quadratic endpoint bounds and exponential estimates for every mixed derivative in (12.1).

The [physical release estimates](../PhysicalEstimates/README.zh.md) prove both bounds of (12.4) for the original normalized normal defect. The two time norms are uniform in the number of cells, for every fixed spatial order.

The [coupled release theorem](../ExactRelease/README.zh.md) constructs two periodic solutions of the original normal equation on the open time slab. Their position estimates share one bounded microscopic translation. A single amplitude threshold works for every sufficiently large period count.

The [embedded release](../EmbeddedRelease/README.zh.md) transfers the initial embedding and length limit to the perturbed trajectory. Simplicity of the whole phase family also yields one chord bound on the open interval.

The [terminal profile theorem](../RealizedProfile/README.zh.md) gives (12.8) on the same orbit as the embedding and length limits. The projection is prescribed before the period count. The translation stays bounded and the remainder is controlled through six spatial derivatives.


## Section 11 and the two comparisons

The [microscopic comparison input](../ComparisonInput/README.zh.md) keeps the entire terminal displacement. This makes the initial difference exactly zero and leaves the vector and normal errors of order $1/N$ through six weighted Fourier orders. The result assumes a smooth forward cell flow.

The [variable-coefficient inverse](../VariableInverse/README.zh.md) treats strictly positive smooth two-scale coefficients in the long-period Wiener norms. A finite product-rule construction gives a uniform fourth-derivative bound and a damping gain on lower derivatives.

The [first comparison](../FirstComparison/README.zh.md) now constructs an exact regular segment from the actual terminal slice, assuming a smooth forward cell. It proves the pointwise normal law and an inverse-period bound through ten spatial derivatives in the free case.

The [nonzero-data stability theorem](../LowTraceStability/README.zh.md) controls the first spatial derivative using a small first-order Wiener norm. An arbitrary finite fifth-order norm enters only in the adjustable ratio of the two time norms.

The [second comparison](../SecondComparison/README.zh.md) produces regular closed motions satisfying the geometric normal equation on the open time interval. A smooth free reference and a sufficiently small first-order displacement are required. The same initial-data threshold works for an interval of penalties.

The [matching theorem](../CommonUnits/README.zh.md) combines the two comparisons with the long history. Under phase separation and cell relaxation it proves a common strict gap relative to the initial length. Matching values alone do not establish smoothness at the two junctions. The long history is free in this theorem.

The [assembled trajectory](../AssembledFamily/README.zh.md) has jointly continuous spatial derivatives through order five on the entire closed slab, including both junctions. Its velocity has one-sided limits on each piece.


## Normal velocity and smoothing

For the free case the [normal projection](../NormalPassages/README.zh.md) has the prescribed two-sided time derivative even at the junctions. Each jump of the vector velocity is a continuous multiple of the spatial derivative.

An [equal-speed parametrization](../BalancedMotion/README.zh.md) preserves each image and has a continuous vector velocity across the two junctions. Its moving origin removes the old tangential speed.

The [intrinsic equation](../EqualPassage/README.zh.md) retains all available joint spatial derivatives, the initial length and the original separating line with its full margin.

In the [semilinear equation](../ThirdOrderBound/README.zh.md) the coefficient of the fourth derivative depends only on time. Correcting the tangential primitive by the curvature times its arclength derivative leaves a remainder of order three.

[Spatial smoothing](../PositiveTimeSpace/README.zh.md) holds on every positive-time subinterval including the terminal slice. A maximum estimate for each mode gains four orders and closes an induction from the initial five continuous spatial derivatives.

[Joint smoothness](../JointRegularity/README.zh.md) now holds on the open time interval, including both former seams. The induction commutes spatial differentiation with the time integral of the velocity.

[A single switch](../SingleSwitch/README.zh.md) suffices for every initial length and gap. The proof removes the tangential velocity by smooth characteristics. The microscopic hypothesis is discharged below.


## Release and ordinary evolution

[Global continuation for a subcritical affine cell](../EternalAngle/README.zh.md) now follows from the initial angle and speed. The conserved displacement is positive. The physical clock covers all positive times, with an explicit exponential energy estimate.

The [free cell through each cut](../GlobalRelease/README.zh.md) is smooth across the release time, keeps the exact initial parametrization and agrees with the equal-speed flow from time two onward.

The [automatic cell exit](../AutomaticExit/README.zh.md) holds for every smooth periodic immersion. The released cell is fixed before the slow phase is chosen. For each such phase a single bound of order $1/t$ controls the wound fast derivative for every positive integer winding number.

[Global closed free flow](../ClosedCurveFlow/README.zh.md) constructs one trajectory for every smooth immersed closed curve, with its original labels at time zero, any integer turning number and joint smoothness at positive times. It supplies the ordinary evolution in Section 5. Strict separation at a later time is a separate geometric condition.

[A reference flow from every smooth immersed loop](../ClosedReference/README.zh.md) proves the physical normal law at time zero and supplies a single smooth benchmark for all positive horizons. Given a shrinking history, the geometric step left for this flow is to establish strict separation from the shrinking point.


</details>

<details>
<summary>Periodic graphs, the matched phase and the whole-curve estimate</summary>

## The two periodic problems in Sections 4 and 6

The [periodic graph solution](../PeriodicGraph/README.zh.md) verifies both the divergence equation (6.2) and the elastic normal law for small signed amplitudes, using an analytic equation for the rescaled forcing.

The [periodic graph estimates](../GraphFloor/README.zh.md) give (6.3) and (6.4) for the same solution, uniformly for all amplitude fractions between zero and one.

The [coupled phase cell](../PeriodicPhase/README.zh.md) solves (4.4) on the negative half-line by treating the density flux as the second unknown.

The [paired periodic graphs](../PairedGraphs/README.zh.md) have identical transition traces, opposite cubic coefficients of ratio two and a uniform positive gap between sufficiently early and late graphs. Localization and closing the ends are separate steps.


## Physical pulse estimates in Section 4

The [physical residual estimates](../IntegratedMass/README.zh.md) establish the two basic bounds in (4.6) on interior patches. The integrated mass estimate includes the switching time.

The [interior pulse theorem](../InteriorPulse/README.zh.md) constructs profiles on any compact set away from the turns. It proves (4.7) and the fifth-order remainder in the slow gain in every fixed spatial norm.

The [closed-time version of (4.6)](../AllTimeOrders/README.zh.md) retains both physical bounds after every fixed fast-time derivative, with left derivatives at the switching time and a single amplitude window for all orders.

The [fast time Fourier estimates](../PulseWindow/README.zh.md) prove (4.12) in the space of continuous functions on the angular interval. The densities are Bochner integrable and give exact inversion on the closed past, with or without the time weight. Finite reflection suffices for these fields without a further cutoff.

## Reflected heat solutions and time Fourier estimates

The [positive reflection identity](../PositiveReflection/README.zh.md) rewrites the same finite extension as a sum of nonnegative terms on every decaying heat exponential. This removes the need for a separate time reparametrization to keep the thickness positive.

The [thickness theorem](../ThinWindow/README.zh.md) supplies the bounds in (3.1), uniform logarithmic derivative estimates and an integrable log deviation at the exact scales of Section 4. The order of matching can be chosen before the construction.

The [global odd heat estimates](../OddFields/README.zh.md) cover the nonstationary height, two spatial derivatives, the smooth slope quotient and the time derivative of the slope in (4.9). The stationary harmonic is split off before applying the exponential weight.

The [weighted square theorem](../WeightedSlopeSquare/README.zh.md) proves (4.11) on the entire time line without logarithmic loss. The proof uses the intrinsic frequency mass of each heat mode and identifies the derivative at the switch.

The [off-turn estimates](../LocalizedOddFields/README.zh.md) finish (4.9) for the smooth band. Two finite differences control all three spatial orders at once, giving the size D / m before the stationary harmonic is added back.

The [flat lift estimates](../LiftEstimates/README.zh.md) give the four powers of n in (4.10) for the actual cutoff, including its mean and the divided slope at the turns.

The [two even heat corrections](../PulseBalance/README.zh.md) satisfy all of (4.10) for the true pulse. Their terminal identity separates the constant shift, local half-gain, oscillation, lift and fast remainder.

The [uniform shift](../CubicShift/README.zh.md) satisfies n Cₙ / λ³ = m₀ / 12 + O(λ²), and the base thickness is negligible compared with Cₙ.

The [assembled background](../PastEmbedding/README.zh.md) is embedded at each past time. A periodic correction with slope at most e / π still leaves a separation of at least e sin q on the upper half circle.

The [terminal reduction](../TerminalTarget/README.zh.md) derives the full target (4.1)–(4.2) from the correction bounds, including the sum of two separate suprema. The [nonlinear chart](../ActualChart/README.zh.md) supplies the correction.

The [two-state identities](../Polarization/README.zh.md) give exact finite differences for (4.15)–(4.17). Symmetric polarization removes the inverse exponential without integrating along a segment.

The [return to (2.1)](../ExactChart/README.zh.md) verifies all three chart equations and the turning trace from a solution of the shifted correction system. The existence of that correction is a separate step.

The [positivity and embedding test](../ChartPositivity/README.zh.md) only uses two weighted correction bounds in addition to the equations and periodicity. It controls both turns and yields a dilation rate strictly above one half.

The [turn calculation](../TurnRegularity/README.zh.md) recovers the strain derivative from a continuous quotient and gives the exact flux at each turn without differentiating that quotient.

The [shrinking history](../ShrinkingHistory/README.zh.md) follows from an interior angular solution with only one bounded point at each sufficiently early time. Conserved mass and winding control length without a uniform slope bound.

The [interior switching theorem](../InteriorSwitch/README.zh.md) preserves (4.1) and (4.2) while requiring only continuity through two spatial derivatives at the endpoint. Smoothness on the open past remains a separate hypothesis.

The [ordinary passage](../OrdinaryPassage/README.zh.md) restores the original angle and scales space and time by n and n⁴. Given the correction and strict height gain, it supplies the switch used by both migration arguments.

An [exact mass decomposition](../CommonMass/README.zh.md) extracts the zero-thickness system at any positive thickness. Two solutions with the same combined sources have a common leading term at every frequency.

The [fixed-domain isomorphism](../DomainEquivalence/README.zh.md) identifies the three-row system with the periodic resolvent and gives joint smooth dependence on the two complex parameters locally at every admissible pair.

The [all-order logarithmic bounds](../LogarithmicBounds/README.zh.md) give the explicit factor $j!16^j L^{j+1}$ for fixed data, a moving-data extension, and joint complex analyticity of the inverse in operator norm.

The [normalized symbol theorem](../NormalizedSymbol/README.zh.md) handles all five actual data components and differentiates all seven output weights, including the continuous turn quotient.

The [reduced low-frequency pair](../ReducedPair/README.zh.md) uses the existing periodic inverse at positive thickness and yields the exact two defects for an arbitrary replacement slope.

The [time-frequency kernel bounds](../ShiftKernelDecay/README.zh.md) implement the two decay regimes in (3.2) on the actual heat-generated thickness, with absolute integrability and pointwise inversion.

The [frequency transfer estimates](../TransferEstimates/README.zh.md) bound both integrated high-frequency errors even when the output frequency is zero.

The [time derivative and mass correction](../ShiftedTime/README.zh.md) follow from the exact difference of output and input frequencies. The [moving multiplier](../MovingRadius/README.zh.md) converts the corrected mass to the physical radius, preserving the time equation exactly.

After [absorbing the logarithmic losses](../HighFrequencyGain/README.zh.md) the high-frequency error is at most $n^{-0.25}$ for height and $n^{-0.01}$ for the mass datum, in their respective norms.

The [physical high-frequency equations](../HighSystem/README.zh.md) include the two signed data errors, the exact middle row at every angle, and both endpoint conditions.

The [high-frequency residual operator](../HighOperator/README.zh.md) acts on the complete five-component source space and has norm at most $n^{-0.01}$.

The [joint high-frequency theorem](../HighSolutionOperator/README.zh.md) gives both bounded complex-linear operators, the full split solution norm, and the exact physical equations with their two controlled residuals.

A [single additional frequency weight](../SlowSpectrum/README.zh.md) propagates the first temporal moment through all the low-frequency multipliers.

The [low height equation](../HeightEquation/README.zh.md) is verified after Fourier inversion, including both spatial derivatives and the time derivative.

The [low-frequency theorem](../LowSolutionOperator/README.zh.md) controls all eleven normalized observations and the full error operator on the same spaces as its high-frequency counterpart.

The [exact moving right inverse](../ExactRightInverse/README.zh.md) cancels both frequency errors in the common five-component source space. All eleven solution coordinates satisfy a uniform polylogarithmic estimate, with all three physical rows verified for the original forcing.

The [fixed slow mass solution](../SquarePreparation/README.zh.md) for (4.11) is obtained at the actual thickness with a polylogarithmic multiple of N^(-1.10), alongside the real right inverse.

The [nonlinear correction theorem](../NonlinearSolver/README.zh.md) constructs one real state satisfying all three split equations with explicit height, flux and mass inputs. Its hypotheses specify bounds and reflection symmetries for the background profiles. The actual chart theorem below verifies these hypotheses.

The [physical chart theorem](../PhysicalChart/README.zh.md) recovers the original equations on the closed past, including the one-sided mass derivative at zero. Under the specified profile and matching assumptions it proves embeddedness and gives the terminal error with explicit constants.

The [actual embedded chart](../ActualChart/README.zh.md) starts with any closed subinterval of the first quadrant and 0 < κ ≤ 1/10000. It attains (4.1) and (4.2) for every sufficiently large even frequency and stays embedded on every past slice. The proof discharges all profile and matching assumptions.

The [conjugate heat equation](../ConjugateEquation/README.zh.md) follows at finite regularity. In the reciprocal metric angle the real and imaginary parts have opposite heat operators, with a spatial primitive in the nonlinear flux.

All [spatial derivatives in the metric angle](../AngularRegularity/README.zh.md) exist on the same negative-time solution. The drift is controlled by one periodic primitive, and each induction step works on an enlarged interval.

[Joint smoothness in the original variables](../OriginalRegularity/README.zh.md) now follows for the same solution throughout the open past, including moving turns. The square of the continuous reciprocal metric is recovered by smooth division at simple horizontal stress zeros.

[A local comparison for immersed free flows](../DiskComparison/README.zh.md) bounds the terminal vertical error by δ³⁷ using only initial agreement on a disk, two initial weighted integrals, a time bound and an exact shallow reference graph. The actual curve need never be presented as a graph.

[The initial-data criterion](../InitialCriteria/README.zh.md) reduces strict positive height on the whole later curve to estimates on the original angular parametrization. It uses radial avoidance where the initial disk is empty and the local height comparison otherwise.

[Prescribed turning and initial length](../FreeMigration/README.zh.md) now follow for every nonzero signed turning number. The two unit orientations stay embedded for a positive initial interval.

The [bounded penalty theorem](../../../PenalizedMigration/PenalizedMigration/Carrier/EmbeddedPenalty.lean) uses the same initial loop and time across the entire prescribed coefficient interval. Its [audit](../../../PenalizedMigration/Research/EmbeddedPenalty/verification.json) is separate from the free case.

The [initial energy calculation](../EnergySequence/README.zh.md) holds for the actual smooth migrating flows after restarting. Their bending energies grow quadratically in the number of oscillations, with an explicit coefficient.

[At fixed total length](../PrescribedEnergy/README.zh.md), either orientation admits simultaneous arbitrary lower bounds on initial bending energy and separation. The product of energy and length counts the square of the covering degree.

[The natural orientation and duration theorem](../NaturalFamily/README.zh.md) proves turning number +1 before any reversal. For these same solutions, the guaranteed initial interval of embedding and the leading correction to the observation time have the same inverse-square scale.

[The exact minimum height](../ExactMinimum/README.zh.md) gives the two-sided estimate (7.8). A local length bound in the reverse direction supplies a terminal point close to the constant reference graph.

</details>

## Scope

[A shrinking embedded phase and a matching ordinary free elastic flow](../ActualReference/README.zh.md) have been constructed on the same slice. [Disk matching](../../Migration/Carrier/WeightedOval/DiskMatching.lean) and [ordinary_at_horizon](../../Migration/Carrier/WeightedOval/EmbeddedMigration.lean) give strict positive height on the whole curve at the time specified in Section 7. The separate linear inverse is in [Migration.Density](https://github.com/qumiha151-wq/lemniscate-stability-lean/tree/research/remaining-open-problems/OpenProblems/Migration/Research/Density). The earlier computer-assisted zero-turning example is independent of this draft.
