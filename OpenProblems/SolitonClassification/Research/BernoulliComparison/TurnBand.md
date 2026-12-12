# A Lean bound on the turn of a low-bending centered arc

Let $X$ be a smooth closed plane pure dilation profile with arclength period $L$ and signed curvature $k$. Suppose $k(l)=0$ and $X(l)$ is the dilation center. Write $U=L\int_0^L k^2\,ds$. Let $T$ denote the absolute turn from $l$ to $l+L/2$, so either choice of orientation gives the same number.

If $U\le36\pi$, the following inequalities hold simultaneously.
$$
 4.32<T<4.85,\qquad |\sin T|>0.9,\qquad
 \frac5{12}\le\left(\frac\pi T\right)^2\le\frac{53}{100},\qquad
 -\frac12\le\left(\frac T\pi\right)^2-\frac94\le\frac3{20}.
$$
The [physical theorem](../../SolitonClassification/TurnBandPhysical.lean) is `ClosedSimilarity.ClosedUnitFrenetCurve.centered_angle_and_frequency`. It accepts the original center, arclength and dilation coefficient. No estimate of a shooting trajectory is required.

## The geometric inequality

The [half-period sign theorem](CenteredHalfSign.md) gives one strict curvature sign in the open half period. Set $d=L/2$, $B=\int_l^{l+d} k^2\,ds$. Centered reflection and periodicity give $4dB=U$. The turn is greater than $\pi$ by the first-turn bound, and $T^2\le dB\le9\pi<4\pi^2$. Put $a=T/2$. After choosing the curvature sign $\sigma$ with $\sigma k>0$, define $f=\sigma\int_l^s k-a$. Its range is $[-a,a]$. The tangent projection of the displacement vanishes, so $\int_l^{l+d}\cos f\,ds=0$. In Lean this projection is obtained by differentiating $Q\cos f-\sigma P\sin f$ where $P=X\cdot N$ and $Q=X\cdot T_{\rm tan}$ relative to the dilation center.

With $w(y)=\sqrt{\cos y-\cos a}$ and $H(a)=\int_0^a w(y)\,dy$, an antiderivative gives $\int_l^{l+d} w(f)\sigma k\,ds=2H(a)$. Cauchy–Schwarz and the projected closure therefore yield
$$
 16H(a)^2\le4dB(-\cos a)\le36\pi(-\cos a).
$$
[Support and arclength proof](../../SolitonClassification/TurnBandGeometry.lean)

## Exact bounds for the elliptic integral

Let $m=\sin^2(a/2)$. Apply the existing [half-angle substitution](../../SolitonClassification/HalfAngleSubstitution.lean) to obtain
$$
 H(a)=2\sqrt2\,m\int_0^{\pi/2}\frac{\cos^2 x}{\sqrt{1-m\sin^2 x}}\,dx .
$$
The degree-twelve polynomial $Q(y)=\sum_{j=0}^{12}\binom{2j}j(y/4)^j$ satisfies $(1-y)Q(y)^2=1-y^{13}E(y)$, where $E$ has positive rational coefficients. Thus $Q(y)\le1/\sqrt{1-y}$ for $0\le y<1$. Applying the [Wallis recurrence](../../SolitonClassification/TurnBandWallis.lean) through the twenty-sixth power gives
$$
 2\pi P(m)^2\le9(2m-1),\qquad
 P(m)=\sum_{j=0}^{12}\frac{\binom{2j}{j}^2}{16^j(j+1)}m^{j+1}.
$$
For each $t$ in $\{39/50,7/8\}$ the difference $P(m)-P(t)-P'(t)(m-t)$ equals $(m-t)^2$ times a polynomial with positive coefficients. The two tangent lines are positive for $m>1/2$. Substituting them and using $\pi>3.14159$ gives two quadratic lower bounds for $2\pi P^2-9(2m-1)$. The first bound is strictly positive at $39/50$ with negative slope there, the second strictly positive at $7/8$ with positive slope there. Hence
$$
                        39/50<m<7/8.
$$
All rational polynomial identities are checked by [Lean](../../SolitonClassification/TurnBandPolynomial.lean). Since $\sin(a-\pi/2)=2m-1$, the bounds $\sin(0.59)<0.56$ and $\sin(0.854)>0.75$ now give the stated angle interval. The [scalar estimates](../../SolitonClassification/TurnBandScalar.lean) also establish the frequency and sine bounds.

## Scope

This verifies the turn interval used in [the analytic centered argument](AnalyticCentered.md). The [returning-arc argument](ReturningArcWithoutEnergyCap.md) and [half-arc contraction](HalfArcContraction.md) are separate from this interval theorem. [Kernel audit](TurnBandVerification.json)
