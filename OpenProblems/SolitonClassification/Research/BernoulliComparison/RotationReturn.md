# Geometric and scalar parts of the reflection argument

The [analytic proof](AnalyticRotation.md) studies a returning arc from a centered inflection. This release checks two parts in Lean. The first starts from a physical curve. The second describes what suffices to eliminate rotation using real-valued estimates.

## Physical return arc

The entry point is `ClosedSimilarity.ClosedUnitFrenetCurve.rotation_return_estimates` in [RotationReturnPhysical.lean](../../SolitonClassification/RotationReturnPhysical.lean). Let $s$ denote arclength, $P=(X-X_0)\cdot N$ and $Q=(X-X_0)\cdot\tau$. The hypotheses are the similarity equation $F=-aP-bQ$, $X(l)=X_0$, $k(l)=0$ and $U\le36\pi$. Set $d=L/2$ and integrate over $[l,l+d]$. The proof recovers $a>0$ and $E=d\int k^2\le9\pi$. Neither a sign for curvature nor a bound on $b/a$ is needed.

[RotationReturnMoments.lean](../../SolitonClassification/RotationReturnMoments.lean) proves the moment identities and the dilation estimate. In the original units these give
$$
 \int FQ=0,\qquad \int F^2=\frac a2\int k^2,\qquad
 \int Fk=ad,\qquad ad^4\le E^2/2<400,\qquad
 \frac ba\int Q^2=\int(-P)Q .
$$
These are the physical arclength forms of (1). In the unit-interval convention the normal support is $H=-P/d$ and the pitch is $b/a$.

[RotationReturnBounds.lean](../../SolitonClassification/RotationReturnBounds.lean) integrates the derivative of $(s-l-d/2)(P^2+Q^2)$. Cauchy–Schwarz and the endpoint values give
$$
 3\left(\int P^2+\int Q^2\right)^2\le d^3\int Q^2,\qquad
 d^2\le\int k^2\int P^2.
$$
The checked version of (2) is
$$
 0.0695^2d^3<\int Q^2,\qquad \int P^2\le 2.71^2\int Q^2 .
$$
The weak upper inequality suffices for the force bound.

## Conditional energy gap

[RotationEnergyGap.lean](../../SolitonClassification/RotationEnergyGap.lean) contains `ClosedSimilarity.BernAdj.RotationEnergy.no_rotation`. The scalar data record the support integrals, the Fourier projections and bounds for the reference potential. Completing a square in the pitch gives (6). Together with the projection and reflection estimates this bounds the odd forcing by $45.5\|p\|_2$, where $p$ is the derivative of the even part of the angle. The normalized odd test gives a lower bound strictly greater than $46\|p\|_2$ if $p\ne0$. Hence $\|p\|_2=0$ and the torque identity forces zero pitch.

The physical theorem above does not yet construct all inputs to the scalar theorem. The remaining steps include deriving the reflected support estimate, the Fourier and angular proximity data, and the integrated odd test from the curve. The [verification record](RotationReturnVerification.json) includes both modules and their new dependencies, the cumulative project import and the axiom audit.
