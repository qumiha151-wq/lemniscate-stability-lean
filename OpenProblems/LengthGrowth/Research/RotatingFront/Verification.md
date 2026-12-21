# Logarithmic length growth and its verification

The construction gives **one smooth closed trajectory** of planar free elastic flow with
$$
       L(t)\sim 2^{5/4}\omega\,t^{1/4}\log t,\qquad
               0.115035<\omega<0.115036 .
$$
The symmetric construction has turning number zero. [Part III](AllTurning.md) provides a trajectory for every prescribed integer turning number with the same coefficient. The [combined manuscript](LogarithmicGrowth.tex) includes all three parts. The flow may be started sufficiently late to have six simple inflections at every time. This is a proposed answer to the length question in [Miura and Wheeler, Section 1.2](https://arxiv.org/abs/2404.12619). It also attains the order in the earlier [finite sign-change estimate](../FiniteSignChanges/FiniteSignChanges.md). The proof is a research manuscript with a finite computer-assisted part and partial Lean verification.

**Formal status.** Lean proves the [smooth closed flow with turning number zero](../../LengthGrowth/ActualFlow/SmoothOutcome.lean) with [exactly six simple inflections at all times](../SixFlow/README.zh.md) and the [three simple zeros of a stationary rotating profile](../ProfileZeros/README.zh.md). The [energy and maximum curvature theorem](../EnergyPeaks/README.zh.md) proves the three limits in Part III, Section 7 for the zero-turn example. The [single-interval construction](../Barrier/README.zh.md) supersedes the older finite checks for existence. [The smooth pure normal flow for every signed turn](../MaterialGrowth/README.zh.md) has the same length coefficient in all classes. [Six simple inflections on every slice](../SixAllTurns/README.zh.md) hold for each signed turn. [Energy and maximum curvature limits](../AllTurnEnergy/README.zh.md) including finite corrections hold in all classes.

## What to read and reproduce

1. [The rotating profile](RotatingFront.md) constructs a complete unbounded-parameter solution of a four-dimensional autonomous system, with bounded position and opposite unit-circle limits. The drift magnitude $\omega$ is selected by a boundary condition at infinity.
2. [The growing interval and closed flow](LogarithmicClosedFlow.md) solves a single forward evolution. The initial data can vary in the construction. After exponential weighting in time this allows the choice of a right inverse without assuming that the profile attracts nearby initial data. A scalar correction imposes geometric closure. The proof works for any such profile with $0<\omega<1/8$.
3. Download [the checker](check_front.py) and [the integer routines](front_data.py) to the same directory. Run **python -B check_front.py** there with ordinary Python 3 and assertions enabled. No packages, data files or numerical ODE solvers are required. Two integers specify the initial node at denominator $2^{128}$. The checker constructs all 896 polynomial steps from these inputs, checks both residuals, the signs used for the zero count, and the matrix bounds. The observed upper bounds printed after rounding up are 12 and 1 for the coarse grid, 8292 and 26 for the full grid. The proof uses only 10000 and 30 for the latter two bounds.
4. [The exact Green checker](exact_green.py) can replace the original checker. Run **python -B exact_green.py** next to the same integer routines. It verifies all 896 polynomial steps and replaces the pairwise interval calculation with exact integer tests at fifteen anchors and within fourteen cells.
5. [Two-column shooting](ShortShooting.md) is an independent proof of the profile and its zero count. Run **python -B short_shoot.py** with the [standalone file](short_shoot.py) and assertions enabled. The 64 polynomial segments run to arclength 48, followed by an analytic tail. This route uses a two-dimensional contraction and a scalar forward error bound. See the [rational check record](ShortShootingVerification.json).
6. These programs check inequalities on finite data. Tail matching, the function-space estimates, the relation of these estimates to the finite checks and the geometric application are mathematical arguments in the manuscripts.

## Lean coverage

The entry is [LengthGrowth.lean](../../LengthGrowth.lean). Each of the following files belongs to this problem alone. The [audit record](RotatingFrontVerification.json) lists the hashes and allowed axioms.

| File | What the Lean kernel checks |
| --- | --- |
| [RotatingBalance](../../LengthGrowth/ActualFlow/RotatingBalance.lean) | The excess integral on a finite segment and its limit on the half-line, given the differential equations and the four limits. |
| [RotatingGrowth](../../LengthGrowth/ActualFlow/RotatingGrowth.lean) | The constant-coefficient gap, a reflection defect equation, the drift identity and the change of time in the growth estimate. |
| [RotatingImplicit](../../LengthGrowth/ActualFlow/RotatingImplicit.lean) | From a bounded approximate inverse, a scalar correction mode, a primitive and the stated norm bounds, the full linear system has a right inverse. The exponential residual and quadratic difference estimates yield a solution of the nonlinear system for all sufficiently large launch lengths. |
| [RotatingFrame](../../LengthGrowth/ActualFlow/RotatingFrame.lean) | For compatible smooth scalar variations, reconstruction of angular and position rates, the moving endpoint calculation, constancy of the reflection axis, the scalar closure law and the physical normal speed. |
| [RotatingPhysical](../../LengthGrowth/ActualFlow/RotatingPhysical.lean) | Physical-time asymptotics including a fixed time shift and eventual strict domination of each multiple of the fourth root. |
| [RotatingEndpoint](../../LengthGrowth/ActualFlow/RotatingEndpoint.lean) | The closure law needs only a continuous initial trace. On a smooth quarter evolution the initial projection and integrability of the drift error imply closure, a fixed axis and the physical asymptotic constant for four copies of the arc. |

The end result of the last module is **conditional**. In Part II, $a'$ belongs to the weighted space in Section 6, hence is integrable by Cauchy–Schwarz with $e^{-\eta\tau/2}$. The endpoint speed error is $a'$. Also $a(\tau)$ has a finite limit, which justifies the use of the offset limit in the physical-time module. The smooth evolution statements can be applied after any positive similarity time, with the corresponding fixed dilation, or directly to the smooth part as in the manuscript.

[Matching the profile](Matching.md) now proves existence on the entire line and the exact zero count from nominal finite data, including a proof of the terminal matrix accuracy. The [additional audit](MatchingVerification.json) records 24 modules.

[The compact Green argument](CompactGreen.md) derives every forcing and terminal column from a two-dimensional determinant and norm checks. Its [four Lean modules](CompactGreenVerification.json) include the projection identity, transfer from the coarse anchors and a binary subdivision estimate for the short products. The integer evaluation remains external.

The [64-segment construction](BalancedFront.md) is independent of the older 896-step table. The Lean kernel has now checked the residual bounds, signs, all joins and both endpoints of the short construction. The [spatial existence theorem](../../LengthGrowth/ActualFlow/ShortBalanced.lean) requires no hypotheses. The [geometric theorem](../../LengthGrowth/ActualFlow/ShortImmersion.lean) also constructs a smooth rotating immersion of the real line with its actual normal velocity, material point motion, three simple inflections and integral balances. See the [geometric proof map](RotatingImmersion.md) and [latest audit](RotatingImmersionVerification.json).

The rotating immersion has no positive period. The [closed-flow audit](../../LengthGrowth/Barrier/FlowAudit.lean) now covers the inverse estimates, regularity and reconstruction of the symmetric counterexample. The earlier module summaries below describe individual steps.

## Prescribed turning number

[The full evolution](../../LengthGrowth/TwoEnds/MaterialGrowth.lean) uses a fixed left tangent, an odd reflection of the angle after subtracting its linear part, and material relabelling. [Audit of the evolution](../MaterialGrowth/verification.json). The [earlier audit](AllTurningVerification.json) covers three supporting modules.

* [Signed geometry and estimate (5)](../CommonAxis/README.zh.md) cover the two initial scalar constraints, including the orientation of the negative endpoint.
* [Exact nonlinear initial closure](../ExactClosure/README.zh.md) realizes the two constraints with smooth right-supported functions. This uses exact triangular columns and a scalar nonlinear solve.
* [Closed initial immersions](../InitialLoops/README.zh.md) have length four times the scale and six simple inflections for every admissible integer turn. The signed curvature is computed from the two coordinate functions.
* [RotatingTwoModes](../../LengthGrowth/ActualFlow/RotatingTwoModes.lean) constructs the two-mode right inverse with a quantitative determinant bound.
* [TurningJoin](../../LengthGrowth/ActualFlow/TurningJoin.lean) verifies the common physical reflection axis, reversed tangent and integer turn from the endpoint equations and initial constraints.
* [TwoEndGrowth](../../LengthGrowth/ActualFlow/TwoEndGrowth.lean) takes the exponentially weighted squared errors in the two endpoint speeds and proves the exact asymptotic coefficient, including a time shift, for the length of the two reflected copies. The assumptions on the speeds are provided by the analytic construction in Part III.
