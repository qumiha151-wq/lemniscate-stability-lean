# Classifying a closed elastic similarity curve from one real coordinate

Let \(\gamma(s)\) be a closed unit-speed planar immersion satisfying the free elastic similarity equation, with arclength period \(L>0\). Choose any real direction \(e\ne 0\) and write \(p(s)=e\cdot\gamma(s)\). The following are sufficient conditions for the curve to be a covered circle or a covered Bernoulli lemniscate. In the Bernoulli alternative the angular velocity of the similarity motion is zero.

- **A finite strip.** The position projection \(p\) has a single-valued meromorphic representative on \(|\operatorname{Im}z|<2L\) which agrees with \(p(s)\) for real \(s\). The result also holds for the velocity projection \(p'\). Poles are permitted in the strip. [StripMeromorphicProjection.lean](../../SolitonClassification/StripMeromorphicProjection.lean)
- **A polynomial relation on a real set.** Either \(p\) or \(p'\) satisfies a polynomial equation of any finite degree with single-valued meromorphic coefficients on the whole complex arclength plane. It suffices for the equation to hold along a real set with a finite accumulation point. At least one coefficient must be nonzero as a meromorphic function. [AlgebraicPositionShapes.lean](../../SolitonClassification/AlgebraicPositionShapes.lean)
- In particular, agreement of one projection with a globally meromorphic germ on a small real arc already suffices. [MeromorphicProjectionGerm.lean](../../SolitonClassification/MeromorphicProjectionGerm.lean)

The same certified rotating immersion with two transverse double points lies outside the algebraic case in **every** nonzero real direction, for both its projected position and its projected velocity. The variable in these algebraic relations is arclength. The unrestricted classification of closed similarity immersions remains open. [RotatingProjectionTranscendence.lean](../../SolitonClassification/RotatingProjectionTranscendence.lean)

## The projected Frenet equation

Set \(V=e\cdot T\), \(N=e\cdot\nu\) for the unit tangent and oriented unit normal. Then \(V'=kN\) and \(V^2+N^2=|e|^2\), hence
\[
       k^2 (|e|^2-V^2)=(V')^2.
\]
The physical position projection is a differentiable periodic function, so \(V\) vanishes at some real point. At that point \(|e|^2-V^2>0\). Real analyticity therefore permits division by this factor in the field of local meromorphic germs, including at a base point where the factor vanishes. [ProjectionCurvatureField.lean](../../SolitonClassification/ProjectionCurvatureField.lean)

If \(V\) is algebraic over the field of meromorphic arclength coefficients, so is \(V'\). Differentiating a separable polynomial relation gives the derivative as a quotient, with the polynomial's derivative in its last variable as denominator. The proof checks nonvanishing in the germ field and differentiates the varying coefficients. Applying the result first to \(p\) also treats an algebraic position projection. The projected Frenet equation now gives algebraicity of \(k\), to which the existing geometric classification applies. [AlgebraicTraceDerivative.lean](../../SolitonClassification/AlgebraicTraceDerivative.lean) and [AlgebraicProfileClassification.lean](../../SolitonClassification/AlgebraicProfileClassification.lean)

For the finite-strip result, suppose the curvature has no global meromorphic extension. The earlier classification supplies a non-meromorphic boundary point within two periods of the real axis. Normalize \(e\) to length one and denote the extended velocity projection by \(G\). If \(G\) is holomorphic at the boundary point, it is bounded along the approaching vertical radius. The projected tangent formula bounds the complex turning angle there, giving an ordinary continuation of the curvature. [FiniteProjectionBoundary.lean](../../SolitonClassification/FiniteProjectionBoundary.lean)

At a pole of \(G\), the reciprocal \(J=1/G\) extends holomorphically with value zero. Choose the analytic square root \(S=\sqrt{1-J^2}\) with value \(1\) at the pole. The meromorphic germ \(K=i(G'/G)/S\) satisfies \(K^2=k^2\) on the interior overlap by the projected Frenet equation. Analyticity on the connected overlap selects \(K\) or \(-K\), giving a compatible meromorphic curvature germ at the boundary point in this case as well. The obstruction excludes both possibilities. [ProjectionPoleGerm.lean](../../SolitonClassification/ProjectionPoleGerm.lean) and [StripProjectionIdentity.lean](../../SolitonClassification/StripProjectionIdentity.lean)
