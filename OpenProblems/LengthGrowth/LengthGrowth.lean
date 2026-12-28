import LengthGrowth.ActualFlow.SmoothOutcome
import LengthGrowth.ActualFlow.PureOutcome
import LengthGrowth.ActualFlow.TimeMixed
import LengthGrowth.ActualFlow.LoopOutcome
import LengthGrowth.ActualFlow.StripOutcome
import LengthGrowth.ActualFlow.ModeOutcome
import LengthGrowth.ActualFlow.PassOutcome
import LengthGrowth.ActualFlow.PassBand
import LengthGrowth.ActualFlow.BellOutcome
import LengthGrowth.ActualFlow.ReadOutcome
import LengthGrowth.ActualFlow.ReadCoreMain
import LengthGrowth.ActualFlow.ReadLowLimit
import LengthGrowth.ActualFlow.ReadSource
import LengthGrowth.ActualFlow.ReadEnergy
import LengthGrowth.ActualFlow.ReadSeed
import LengthGrowth.ActualFlow.ReadPath
import LengthGrowth.ActualFlow.ReadInitial
import LengthGrowth.ActualFlow.EndSecond
import LengthGrowth.ActualFlow.EndReduced
import LengthGrowth.ActualFlow.QuadFront
import LengthGrowth.ActualFlow.ScaleEndMixed
import LengthGrowth.ActualFlow.SeedMain
import LengthGrowth.ActualFlow.GapMain
import LengthGrowth.ActualFlow.ScaleRestore
import LengthGrowth.ActualFlow.FluxMain
import LengthGrowth.ActualFlow.LoopMain
import LengthGrowth.ActualFlow.ChordMain
import LengthGrowth.ActualFlow.WaveMain
import LengthGrowth.ActualFlow.ArcConcrete
import LengthGrowth.ActualFlow.TwinPhase
import LengthGrowth.ActualFlow.GateMain
import LengthGrowth.ActualFlow.JoinInitial
import LengthGrowth.ActualFlow.JoinMain
import LengthGrowth.ActualFlow.EdgeFull
import LengthGrowth.ActualFlow.EdgePair
import LengthGrowth.ActualFlow.EdgeUnweight
import LengthGrowth.ActualFlow.CorrectorJoint
import LengthGrowth.ActualFlow.RowsMaximal
import LengthGrowth.ActualFlow.RowsLine
import LengthGrowth.ActualFlow.RowsFar
import LengthGrowth.ActualFlow.RowsPerturbation
import LengthGrowth.ActualFlow.ShortLocalization
import LengthGrowth.ActualFlow.ShortMultiplier
import LengthGrowth.ActualFlow.ShortDrift
import LengthGrowth.ActualFlow.ShortImmersion
import LengthGrowth.ActualFlow.ShortBalanced
import LengthGrowth.ActualFlow.ShortSigns
import LengthGrowth.ActualFlow.RealPlaneSharp
import LengthGrowth.ActualFlow.ShortProfile
import LengthGrowth.ActualFlow.RotatingAdjugate
import LengthGrowth.ActualFlow.RotatingZeros
import LengthGrowth.ActualFlow.TurningJoin
import LengthGrowth.ActualFlow.RotatingTwoModes
import LengthGrowth.ActualFlow.TwoEndGrowth
import LengthGrowth.ActualFlow.RotatingEndpoint
import LengthGrowth.ActualFlow.RotatingImplicit
import LengthGrowth.ActualFlow.PhaseSplit
import LengthGrowth.ActualFlow.PhaseEllipse
import LengthGrowth.ActualFlow.NashSharp
import LengthGrowth.ActualFlow.NashDeficitTurn
import LengthGrowth.ActualFlow.BernoulliExpansion
import LengthGrowth.ActualFlow.BernoulliBarrier
import LengthGrowth.ActualFlow.RadiusPacking
import LengthGrowth.ActualFlow.AveragedFlowTransfer
import LengthGrowth.ActualFlow.AveragedAbsorption
import LengthGrowth.ActualFlow.AveragedEnergyDecay
import LengthGrowth.ActualFlow.AveragingRadius
import LengthGrowth.ActualFlow.DirectionalTurningWindow
import LengthGrowth.ActualFlow.PhaseMassOptimization
import LengthGrowth.ActualFlow.PacketRecordCost
import LengthGrowth.ActualFlow.ClosedStressAlignment
import LengthGrowth.ActualFlow.RadialIntrinsicBasin
import LengthGrowth.ActualFlow.RadialRawLength
import LengthGrowth.ActualFlow.RadialRawSharp
import LengthGrowth.ActualFlow.RadialSlabJetTrace
import LengthGrowth.ActualFlow.RadialFirstLoss
import LengthGrowth.ActualFlow.RadialForwardEndpoint
import LengthGrowth.ActualFlow.RadialGeometricEvolution
import LengthGrowth.ActualFlow.RadialFieldLength
import LengthGrowth.ActualFlow.RadialSmoothSpectra
import LengthGrowth.ActualFlow.RadialInitialLength
import LengthGrowth.ActualFlow.RadialGroupedProduct
import LengthGrowth.ActualFlow.RadialPhysicalRate
import LengthGrowth.ActualFlow.RadialModeBudget
import LengthGrowth.ActualFlow.CalibratedLength
import LengthGrowth.ActualFlow.NashInitialTurn
import LengthGrowth.ActualFlow.TruncatedCurvatureForce
import LengthGrowth.ActualFlow.CurvaturePhaseDefect
import LengthGrowth.ActualFlow.RotationalPropagation
import LengthGrowth.ActualFlow.RotationalCell
import LengthGrowth.ActualFlow.SimilarityWork
import LengthGrowth.ActualFlow.TangentKernelCut
import LengthGrowth.ActualFlow.FourierTranslationTrace
import LengthGrowth.ActualFlow.IncreasingRecordIndex
import LengthGrowth.ActualFlow.IndexPartition
import LengthGrowth.ActualFlow.RectangularJacobiFields
import LengthGrowth.ActualFlow.GraphHessianCoercivity
import LengthGrowth.ActualFlow.WaveFormationFlux
import LengthGrowth.ActualFlow.GraphConservationChecks
import LengthGrowth.ActualFlow.HessianTimeBudget
import LengthGrowth.ActualFlow.StripHairpinDirection
import LengthGrowth.ActualFlow.MaterialForceMaximum
import LengthGrowth.ActualFlow.StripLocalTurnRecords
import LengthGrowth.ActualFlow.SubcriticalWidthQuarterGrowth
import LengthGrowth.ActualFlow.FifthRootWidthFlow
import LengthGrowth.ActualFlow.EndpointHalfEnvelope
import LengthGrowth.ActualFlow.RadiusMomentClock
import LengthGrowth.ActualFlow.RadiusMomentEnvelope
import LengthGrowth.ActualFlow.BendingCutoffFlux
import LengthGrowth.ActualFlow.ProjectedDilation
import LengthGrowth.ActualFlow.RecordEnergyWindow
import LengthGrowth.ActualFlow.RecordCommutatorWord
import LengthGrowth.ActualFlow.RecordSweptAreaDuration
import LengthGrowth.ActualFlow.MulticoverOptimalOrder
import LengthGrowth.ActualFlow.MulticoverSharpLength
import LengthGrowth.ActualFlow.MulticoverWinding
import LengthGrowth.ActualFlow.TangentIncrementCriterion
import LengthGrowth.ActualFlow.TangentTailEquivalence
import LengthGrowth.ActualFlow.DefectSharpLengthLimit
import LengthGrowth.ActualFlow.DefectAttraction
import LengthGrowth.ActualFlow.DefectExplicitLength
import LengthGrowth.ActualFlow.DefectCenteredCurvature
import LengthGrowth.ActualFlow.DefectFourInvariant
import LengthGrowth.ActualFlow.PhysicalAnnularFlux
import LengthGrowth.ActualFlow.HighRecordExcursions
import LengthGrowth.ActualFlow.NodalRecords
import LengthGrowth.ActualFlow.NodalSquare
import LengthGrowth.ActualFlow.StressBandMass
import LengthGrowth.ActualFlow.PhysicalEqualityCircle
import LengthGrowth.ActualFlow.ExpandingPhysicalWidth
import LengthGrowth.ActualFlow.SaturationRadius
import LengthGrowth.ActualFlow.ActualInflectionDuration
import LengthGrowth.ActualFlow.RecordForceWindow
import LengthGrowth.ActualFlow.LemniscateAngularClock
import LengthGrowth.ActualFlow.CompactInflectionRate
import LengthGrowth.ActualFlow.PhysicalInflectionRate
import LengthGrowth.ActualFlow.ContinuousInflectionMajorant
import LengthGrowth.ActualFlow.ExactInflectionGrowth
import LengthGrowth.ActualFlow.MaterialTurnFlux
import LengthGrowth.ActualFlow.InflectionEndpointMass
import LengthGrowth.ActualFlow.TurningEnvelope
import LengthGrowth.ActualFlow.CyclicTurnVariation
import LengthGrowth.ActualFlow.CyclicTurnEnvelope
import LengthGrowth.ActualFlow.MaterialTurnPrimitives
import LengthGrowth.ActualFlow.MaterialTurnContinuity
import LengthGrowth.ActualFlow.InitialTurnBound
import LengthGrowth.ActualFlow.TurningLabels
import LengthGrowth.ActualFlow.InflectionRootSigns
import LengthGrowth.ActualFlow.IntegrableTurningBudget
import LengthGrowth.ActualFlow.InflectionVelocitySeparation
import LengthGrowth.ActualFlow.InflectionQuarterFlow
import LengthGrowth.ActualFlow.IntegrableInflectionGrowth
import LengthGrowth.ActualFlow.PointStress
import LengthGrowth.ActualFlow.SpatialLocalization
import LengthGrowth.ActualFlow.MaterialWeightedRate
import LengthGrowth.ActualFlow.ForceAngularSpeed
import LengthGrowth.ActualFlow.RecurringLength
import LengthGrowth.ActualFlow.FrequencyBackward
import LengthGrowth.ActualFlow.RMSPowerGrowth
import LengthGrowth.ActualFlow.RadiusGrowth
import LengthGrowth.ActualFlow.TurningCompactFlow
import LengthGrowth.ActualFlow.CriticalOsgoodFlow
import LengthGrowth.ActualFlow.CriticalDensityIndexFlow
import LengthGrowth.ActualFlow.FiniteSignTheorem
import LengthGrowth.ActualFlow.ExplicitCubicThreshold
import LengthGrowth.OscillatorPeriodNumerator
import LengthGrowth.ActualFlow.StrictHalfTransfer
import LengthGrowth.ActualFlow.AffineForceCompatibility
import LengthGrowth.ActualFlow.CubicMomentDecay
import LengthGrowth.ActualFlow.CubicHalfThreshold
import LengthGrowth.ActualFlow.JellyfishGrowth
import LengthGrowth.ActualFlow.GrowthEnvelope
import LengthGrowth.ActualFlow.SharpCircle
import LengthGrowth.ActualFlow.StripCoercivity
import LengthGrowth.ActualFlow.AmbientMaterial
import LengthGrowth.ActualFlow.PhysicalTimeAverage
import LengthGrowth.ActualFlow.AmbientCoercivity
import LengthGrowth.ActualFlow.RescaledRecordWindow
import LengthGrowth.ActualFlow.RecordCurvature
import LengthGrowth.ActualFlow.RecordWindowInterior
import LengthGrowth.ActualFlow.GrowthEquivalence
import LengthGrowth.ActualFlow.RelativeEnergy
import LengthGrowth.ActualFlow.ProductWindow
import LengthGrowth.ActualFlow.ConditionalQuarterGrowth
import LengthGrowth.ActualFlow.ArclengthCoercivity
import LengthGrowth.ActualFlow.NormalizedProduct
import LengthGrowth.ActualFlow.ForwardDissipation
import LengthGrowth.SubsqrtGrowth
import LengthGrowth.CurveFromPosition
import LengthGrowth.ScalarDissipation
import LengthGrowth.ElasticStress
import LengthGrowth.AbsoluteCurvatureCoercivity
import LengthGrowth.CircleConnectionBacktracking
import LengthGrowth.TwoEnds.AllTurnLimits
import LengthGrowth.LongChords.ZeroConclusion

/-!
# Length growth of closed planar free elastic flows

The joint theorem in `TwoEnds.AllTurnLimits` gives a smooth normal flow for
every integer turning number, with six simple inflections at each time and
length asymptotic to a positive constant times t^(1/4) log t. This rules
out the unrestricted fourth-root upper bound.

`LongChords.ZeroConclusion` gives the phase theorem through zero stress
under a weighted loss hypothesis. Its imports include the positive-stress
phase, the marked limit and the length recovery theorem. These conditional
estimates on a time interval are compatible with the example above.

## The earlier estimates and their hypotheses

`FreeElasticScalar.secant_sq_le_energy_drop` derives a finite-interval
secant bound from scalar derivative and dissipation hypotheses. The new
ActualFlow chain derives those laws from a genuine smooth periodic position
family satisfying the actual normal FEF equation on an open time domain:
L' = integral k F ds and E' = -integral F^2 ds. Actual spatial-jet continuity
extends the integral and secant laws to initial time. For a global forward
classical normal FEF with the stated initial regularity it proves
L(t)/sqrt(t) tends to zero. It proves neither global existence for arbitrary
initial curves nor the unrestricted quarter-power upper bound.

`FreeElasticScalar.conditional_fourth_power_bound` uses the intermediate
value theorem and assumes the restart estimate and a uniform bound on
E(s)*L(s). It proves L(t)^4 <= max ((2*L(0))^4) (16*K^2*t), without
assuming monotonicity of length. The uniform normalized-energy bound
remains a hypothesis, not a proved property of every geometric flow.

Run this independent project from its own directory:
  lake +leanprover/lean4:v4.33.1 update
  lake +leanprover/lean4:v4.33.1 exe cache get
  lake +leanprover/lean4:v4.33.1 build

This project does not import the stability or migration projects.

The static geometric proof now derives, for every `ClosedFrenetCurve`,
  2^(-24) * |k(s)|^6 <= E*D,
  2^(-18) * E^5/A^6 <= D,
where E, D and A are the actual integrals of k^2/2, (k''+k^3/2)^2 and |k|.
Closure, the positive curvature maximum, stress estimates and the closing
contradiction are derived from the periodic curve and Frenet equations.
The final theorems assume no coercivity or stress bound.
A uniform bound on total absolute curvature along arbitrary flows is still
missing. These static estimates do not resolve general quarter-power growth.

`CircleConnection.SupportProfile.not_monotone_curvature` rules out globally
nondecreasing curvature in a profile joining the two oriented unit-circle
states. It uses only the Frenet support equations and endpoint limits.
It does not assert existence of such a profile or a general growth bound.
-/

/-!
The actual arclength adapter constructs a global smooth parameter inverse
from arbitrary-speed position and transports curvature, force, E, D and A.
It supplies the legacy static coercivity bounds for the actual material
integrals of each forward slice, including time zero. It also proves E>0
and the coarse bound A>=1; it does not prove a uniform-in-time A bound.

For actual forward normal FEF, NormalizedProduct defines e=E L and proves
e'=E ell-L D, (e^2)'<=E^4, and
e(t)^2-e(s)^2<=integral_s^t E(r)^4 dr for 0<=s<=t.
See ArclengthAndProductScope.txt for the scope of this estimate.
-/

/-!
ProductWindow proves a physical-time dissipation estimate for actual forward
normal FEF using only endpoint gain of e=EL and the actual budget U=int E^4.
For Z=int D/E and U<e(t)^2 it proves (e(t)^2-U)Z<=2U.

ConditionalQuarterGrowth separately assumes a UNIFORM bound A(t)<=A0 for
the actual total absolute curvature. It derives explicit energy decay and
L(t)+sqrt(t)E(t)<=L(0)+64 A0 sqrt(A0) fourthRoot(t).
The bound on A is essential for this argument.
See ProductWindowAndConditionalGrowthScope.txt for precise scope.
-/

/-!
GrowthEquivalence proves an exact reduction for one actual forward normal
FEF: bounded actual absolute curvature, bounded actual E*L, a quarter-power
length upper bound, and quarter-power energy decay are equivalent. It does
NOT assert that any of these properties holds for every flow. Constants
may depend on the entire given flow. The weak virial coefficient is 2^-21.

RelativeEnergy gives exact Z=log E(s)-log E(t), E(s)/E(t)=exp Z,
U exp(-4Z)<=E(t)^4(t-s)<=U, and normalized energy loss exp Z-1 on 0<=s<=t.
This is exact window accounting, not an ancient-window or clock-inverse
construction. See GrowthEquivalenceScope.txt.
-/

/-!
For the actual closed flow, a signed cubic curvature ratio with liminf above
one half gives quarter-power length growth. When the ratio stays at least
one on a tail, the curvature oscillation tends to zero. See
Research/CurvatureMomentFormalization.txt and Research/HalfThreshold.md.
-/

/-!
The analytic oscillator period numerator, the critical affine-force
rigidity theorem and the conditional static-gap-to-flow transfer are
included above. Research/CurvatureMomentGap contains proofs and the
boundaries of the formal verification.
-/
