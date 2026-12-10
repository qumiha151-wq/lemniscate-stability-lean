# The exact initial curve and its Fourier launch

The Lean definition of the reference curve uses all 500 integer triples of the published coefficient table in their original order, the constant term and both dyadic corrections. Let $\phi$ be the resulting real trigonometric polynomial, $T=e^{i\phi}$ and $g$ the average of $T$. The centered curve $Y_0$ and the affine half-turn $X_0=-Y_0+9i/40$ are the ones specified in the example. [Original definition](InitialCurve.md) · [Exact integer table](../../Migration/ConcreteAngleTable.lean) · [Angle polynomial](../../Migration/ConcreteAngle.lean)

## Closure and regularity

The initial angle has nonzero derivative at the basepoint. The integer coefficients in the table contribute an integer divided by $2^{46}$ to the derivative. The first sine correction has odd numerator and denominator $2^{105}$, so the derivative cannot vanish. Consequently $T$ is nonconstant. The mean of this continuous, nonconstant unit-vector field lies strictly inside the unit disk. The derivative of $X_0$ is $-8(T-g)$, which is everywhere nonzero, and the curve closes exactly after one period. The actual curve is smooth and has zero total signed curvature. These analytic kernel proofs are independent of the much smaller numerical estimate for $|g|$. [Strict average estimate](../../Migration/ClosureMean.lean) · [Exact immersion](../../Migration/ReferenceImmersion.lean) · [Smoothness and total turning](../../Migration/ReferenceGeometry.lean)

## The initial angle after closure projection

Before the half-turn the tangent direction is the phase of $T-g$. Its exact real argument is

$$
\phi+\arg(1-g e^{-i\phi}).
$$

The residual factor has positive real part because $|g|<1$, so this correction is a single differentiable periodic real function. For the reflected curve the base angle is $\phi+\pi$ and the discarded vector is $-g$. Lean also shows that the strict disk bound follows from regularity whenever a periodic primitive of the stated form is already given. [Phase and unit tangent](../../Migration/ProjectedInitialAngle.lean) · [Closed-curve argument](../../Migration/ProjectedClosedRegular.lean)

For a smooth periodic immersion that starts at this exact $X_0$ and solves the free elastic normal velocity equation in the interval interior, the reference theorem constructs the Fourier solution. Smoothness up to the two endpoints suffices. Its initial angle is the corrected phase above, composed with the actual arclength change of labels. Its tangent represents the moving curve, and its Fourier data satisfy the native Picard equation. [Forward reference launch](../../Migration/ReferenceForward.lean) · [Exact curve and its periodicity](../../Migration/ReferenceImmersion.lean) · [General closure-projected launch](../../Migration/ClosedTimeProjected.lean)

The endpoint proof uses the smooth time map $t=a+(b-a)(1-\cos u)/2$, which takes values in $[a,b]$ and covers this interval once as $u$ runs from $0$ to $\pi$. Composing the given immersion with this map provides a smooth family without evaluating the motion outside its physical domain. In the interior, returning to physical time cancels the extra factor in the normal speed. A continuous change of time gives the native Fourier equation including both endpoints. [Closed-time geometric theorem](../../Migration/MaterialClosedTimeOrbit.lean) · [Folded material family](../../Migration/MaterialTimeFold.lean)

This identifies the concrete initial configuration. Existence of the full forward flow and propagation of its errors to the final half-plane comparison are further steps in the migration proof.
