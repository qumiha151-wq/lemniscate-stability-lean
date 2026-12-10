# Fourth-root length growth from the initial bending energy

Let a smooth immersed closed plane curve evolve for all forward times by the free elastic flow. Write \(L(t)\) for its length, \(k\) for its signed curvature, and \(U(t)=L(t)\int k^2\,ds\). This quantity is invariant under dilation. Each of the following initial conditions implies \(L(t)=O((1+t)^{1/4})\).

* For any initial turning number, it suffices that \(U(0)<\pi^4\).
* If the initial tangent makes one full turn in either direction, it suffices that \(U(0)\le(57069/5000)\pi^2\). Equality is included. In this case the same energy ceiling holds at every forward time.

The turning number counts the net number of rotations of the unit tangent during one trip around the parametrized curve. The two numerical ceilings are approximately 97.4091 and 112.6497. The unrestricted question in section 1.2 of Miura and Wheeler remains open. [Original question](https://arxiv.org/html/2404.12619v3#S1.SS2)

## Proof

Let \(E=\tfrac12\int k^2\,ds\), let \(F=k_{ss}+k^3/2\) be the elastic force and let \(D=\int F^2\,ds\). The actual flow satisfies \((EL)'=E\int kF\,ds-LD\), including the corresponding one-sided derivative at time zero. For signed turning \(\pm1\) and \(4\pi^2<U\le(57069/5000)\pi^2\), the sign-split periodic interpolation inequalities give a strictly negative derivative. Reflection gives the same sign for clockwise curves. [Periodic inequalities](../../LengthGrowth/ActualFlow/NashPeriodicMoments.lean) · [Curvature and force estimate](../../LengthGrowth/ActualFlow/NashSliceSign.lean)

For arbitrary turning, first choose a number \(C\) strictly between \(\max\{4\pi^2,U(0)\}\) and \(\pi^4\). At every slice with \(U=C\), zero turning is excluded by a tangent-angle Wirtinger estimate. The squared curvature integral bounds the absolute turning number and excludes all absolute turning numbers at least two. The product derivative is therefore strictly negative at the level \(C\). The one-sided barrier theorem gives \(U(t)\le C\) for all \(t\). A uniform energy–length bound controls total absolute curvature by Cauchy–Schwarz. The length estimate for bounded total absolute curvature then gives the asserted rate. [Forward barrier and fourth-root estimate](../../LengthGrowth/ActualFlow/NashLengthBarrier.lean)

For initial turning \(\pm1\), integrate the material curvature evolution over one period. The fluxes at the two endpoints agree by periodicity, and continuity at the initial time proves that total signed curvature is conserved. Choose the upper ceiling itself for \(C\) and apply the same inward derivative argument. Both assumptions of this theorem are evaluated on the initial immersion. [Turning conservation](../../LengthGrowth/ActualFlow/NashTurningConservation.lean) · [Higher initial threshold](../../LengthGrowth/ActualFlow/NashInitialTurn.lean)
