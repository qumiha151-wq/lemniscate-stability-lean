# A monic relation in arclength forces a covered circle

Let $k$ be the signed curvature in real arclength of a smooth closed immersed free-elastic similarity profile. Suppose some positive integer $n$ and entire functions $A_0,\ldots,A_{n-1}$ satisfy
\[
k(s)^n+\sum_{j=0}^{n-1} A_j(s)k(s)^j=0
\]
on a set of real arclengths with a finite accumulation point. Then $k$ is a nonzero constant and the actual plane curve is a covered circle. The theorem allows arbitrary rotation, dilation and translation in the similarity equation, arbitrary winding and arbitrary growth of the coefficient functions. Every covered circle satisfies such a relation of degree one. [Coordinate classification](../../SolitonClassification/EntireIntegralCircle.lean)

In particular, if any positive integer power $k^m$ agrees with an entire function at such arclengths, the curve is a covered circle. This applies to the unsigned curvature data $k^2$ and to any positive power given by a finite trigonometric sum. [Positive powers](../../SolitonClassification/EntirePowerCircle.lean)

## The complex stress system

After centering the profile, introduce $v=k'$, $F=k''+k^3/2$ and the second stress component $h$. In complex arclength the autonomous polynomial system is
\[
 k'=v,\qquad v'=F-k^3/2,\qquad F'=kh-b,\qquad h'=a-kF.
\]
The real Frenet and support equations realize the physical profile as an actual solution. Complex solution germs with the same initial state agree by real ODE uniqueness along a horizontal line and holomorphic uniqueness. A convergent power-series construction gives a common positive holomorphic existence radius on each bounded set of initial states. The construction adds the coordinate $k^2$ to make the system quadratic. [Physical state and uniqueness](../../SolitonClassification/ComplexStressRealProfile.lean) · [Uniform existence](../../SolitonClassification/ComplexStressLocalExistence.lean)

The physical curvature is therefore real analytic, so its polynomial relation holds along the whole real line. On each solution disk centered at arclength zero, the identity theorem gives the same relation throughout that disk. Every root $q$ of a monic polynomial satisfies $|q|\le \max(1,\sum_j |A_j|)$. On solution disks of radius at most $R$, this gives one uniform bound $M_R$ for $|k|$ from the maximum of a continuous function on the closed radius-$R$ disk. [Monic root bound](../../SolitonClassification/ComplexStressMonicBound.lean)

With $|k|\le M_R$, the stress system has at most linear growth in the full state. Grönwall's inequality along the radial line segments gives a common bound for the entire state, depending only on the initial state, $R$, the coefficients and $a,b$. Thus the local existence radius has a fixed positive lower bound at every point on every such solution disk. [State estimate](../../SolitonClassification/ComplexStressRadiusBounds.lean)

If a solution is already available on a disk of radius $r$, attach the local solution disks of this fixed radius $d$ at all its interior points. When two of the new disks meet, the midpoint of their centers lies in both disks and in the original disk. Uniqueness identifies both solutions there and on their connected overlap. The resulting solution extends to the disk of radius $r+d$. Iterating reaches any prescribed $R$. Gluing concentric solutions then gives one entire complex curvature agreeing with the physical curvature on the whole real axis. Entire-curvature rigidity identifies the position of the curve. Every step through this conclusion has been verified in Lean. [Disk gluing](../../SolitonClassification/ComplexStressDiskGluing.lean) · [Global continuation](../../SolitonClassification/ComplexStressContinuation.lean) · [Continuation from the monic relation](../../SolitonClassification/ComplexStressMonicContinuation.lean)

The theorem leaves open the classification of smooth closed profiles with unrestricted curvature. A polynomial relation whose leading coefficient has zeros gives a different hypothesis, since dividing by that coefficient can introduce poles.
