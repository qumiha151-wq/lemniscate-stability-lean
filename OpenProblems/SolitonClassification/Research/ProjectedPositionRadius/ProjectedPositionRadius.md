# Real position projections of closed elastic similarity curves

Let \(\gamma(s)\) be a smooth closed unit-speed planar similarity profile for the free elastic flow. Write \(L>0\) for an arclength period and \(k\) for its signed curvature. For a real unit vector \(e\), let \(p_e(s)=e\cdot\gamma(s)\). Denote the real Taylor radius of a function \(h\) at \(t\) by \(\rho(h,t)\), allowing \(+\infty\).

## Statements

1. For every real \(t\) and every real unit vector \(e\),
   \[
      \rho(p_e,t)=\rho(k,t).
   \]
   The center and direction can be chosen independently. Translations of the position affect only its constant Taylor coefficient.
2. If for one \(t,e\) the Taylor radius of \(p_e\) is at least \(\sqrt{17}\,L/2\), the profile is a covered circle. The same conclusion holds if a single \(p_e\) extends holomorphically to the full strip \(\lvert\operatorname{Im}s\rvert<2L\). The strip is open, and this statement requires no regularity at its boundary.
3. For every profile whose curvature has no single-valued meromorphic extension to the entire arclength plane, there exist \(0<R<2L\), \(t\in[0,L]\), and a holomorphic curvature representative \(f\) in \(\lvert\operatorname{Im}s\rvert<R\) such that
   \[
   \sup_{0\le y<R}
   \left|\int_0^y \operatorname{Re} f(t+iu)\,du\right|=+\infty.
   \]
   Here \(R\) is the maximal half-width of meromorphic extension. This obstruction is attained by the certified rotating closed immersion with two transverse double points.

The first two statements and the integral obstruction are kernel checked in [ProjectedPositionRadius.lean](../../SolitonClassification/ProjectedPositionRadius.lean) and [PhysicalTurnEscape.lean](../../SolitonClassification/PhysicalTurnEscape.lean). The geometric classification of all profiles with shorter Taylor radii remains open.

## How one projected coordinate controls the curvature

In complex arclength, the stress variables \((k,v,F,H)\) of a similarity profile satisfy
\[
  k'=v,\qquad v'=F-k^3/2,\qquad F'=kH-b,\qquad H'=a-kF .
\]
Here \(a,b\) are the dilation and rotation rates. On a disk carrying the physical curvature germ, the other three components can be reconstructed without dividing by the curvature. Set \(v=k'\) and \(F=k''+k^3/2\), then integrate \(H'=a-kF\) with its real initial value. The identity theorem propagates \(F'=kH-b\) from the real solution chart. Choose the primitive \(\theta'=k\) with \(\theta(t)=0\). [PhysicalDiskLift.lean](../../SolitonClassification/PhysicalDiskLift.lean)

For \(j=i\) or \(-i\), two product derivatives cancel the nonlinear terms,
\[
  [e^{j\theta}(F+jH)]'=(-b+ja)e^{j\theta},
  \qquad
  [e^{-j\theta}(v+j k^2/2)]'=Fe^{-j\theta}.
\]
On a bounded convex set, a bound for \(\lvert\operatorname{Im}\theta\rvert\) bounds both exponential factors and their inverses. Integrating the first identities bounds \(F,H\). Integrating the second then bounds \(v,k^2\), hence the whole state. This argument also applies to a half-open line segment. [ComplexTurnModes.lean](../../SolitonClassification/ComplexTurnModes.lean) and [FiniteTurnBound.lean](../../SolitonClassification/FiniteTurnBound.lean)

Now suppose \(G=p_e'\) extends holomorphically past a disk on which \(k\) is defined. There is a constant \(A\) of modulus one, determined by the initial tangent and \(e\), with
\[
     2G=Ae^{i\theta}+\overline A e^{-i\theta}.
\]
The two summands have product one. If \(|G|\le M\), each summand has modulus at most \(2M+1\), so \(\lvert\operatorname{Im}\theta\rvert\le\log(2M+1)\). This controls the stress throughout any smaller disk. A uniformly bounded stress admits local holomorphic solution charts of a common positive radius. The charts glue to enlarge the disk. Thus \(p_e\) cannot have a Taylor radius strictly larger than that of \(k\). In the reverse direction, two primitives on the disk reconstruct the angle and the projected position from \(k\). [TurnProjectionTrace.lean](../../SolitonClassification/TurnProjectionTrace.lean), [ProjectedDiskCurvature.lean](../../SolitonClassification/ProjectedDiskCurvature.lean), and [CurvatureProjectionDisk.lean](../../SolitonClassification/CurvatureProjectionDisk.lean)

For the strip criterion, the real-centered curvature disks cover the whole strip and their real traces agree on every overlapping diameter. The earlier two-period holomorphic classification then gives the circle parametrization. [RealDiskStrip.lean](../../SolitonClassification/RealDiskStrip.lean) and [PhysicalTwoPeriodBoundary.lean](../../SolitonClassification/PhysicalTwoPeriodBoundary.lean)

At the upper obstructed point \(t+iR\), the imaginary part of \(\theta(t+iy)\) is the signed integral in statement 3. A bound on that integral would keep the state bounded on the entire vertical radius and give a holomorphic chart reaching the endpoint. This contradicts the previously verified boundary obstruction. [VerticalTurningIntegral.lean](../../SolitonClassification/VerticalTurningIntegral.lean) and [TurnBoundaryGerm.lean](../../SolitonClassification/TurnBoundaryGerm.lean)
