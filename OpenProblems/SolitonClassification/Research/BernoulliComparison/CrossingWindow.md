# The crossing angle from two supporting lines

For any smooth immersed plane curve of turning number zero with $U=L\int k^2\,ds\le36\pi$, let $\beta$ be the angle in $(0,\pi)$ between the oriented tangent vectors at the double point. Then
$$
           0.573<\cos(\beta/2)<0.73,\qquad 1.504<\beta<1.922 .
$$
This tightens the [earlier crossing estimate](../LowBending/LeastProfileGeometry.md). The proof replaces the grid in the angle and quadrature variables by two polynomial tangents and an elementary tail integral.

## A weighted variation bound

By [the single-crossing result](../LowBending/SingleCrossing.md), cutting at the two visits gives two returning Jordan arcs with opposite signed turns of magnitude $2\sigma=2\pi-\beta$. Since $\sum_i\sqrt{L_i\int_i k^2\,ds}\le\sqrt U$, one has a returning arc of length one after scaling, with $\int k^2\le9\pi$. Choose a tangent-angle lift with range $[-a,a]$. We have $\sigma\le a$ and $2a\le\int |k|\le\sqrt{9\pi}<2\pi$.

Write $w(t)=\sqrt{\cos t-\cos a}$. The variation along this arc of a primitive of $w$ composed with the tangent angle is at least twice its range minus the absolute endpoint difference. This follows by partitioning at a minimum and a maximum, in either order. Among all intervals of length $2\sigma$ in $[-a,a]$ the integral of $w$ is largest on the centered one, by evenness and monotone decrease on the positive half. Thus the variation is at least $2\int_0^a w +2\int_\sigma^a w$. Closure and Cauchy–Schwarz give the upper bound $3\sqrt{\pi x}$, where $x=-\cos a$. Put $y=-\cos\sigma=\cos(\beta/2)$ and $m=(1+x)/2$. Then $0<y\le x<1$ and
$$
 4\sqrt2\,m\int_0^{\pi/2}\frac{\cos^2 t}{\sqrt{1-m\sin^2 t}}\,dt
      +J\le3\sqrt{\pi x},\qquad J=2\int_\sigma^a w .
$$
This uses the substitution $\sin(t/2)=\sqrt m\sin r$ in the original integral from zero to $a$.

## Two rational bounds

Set
$$
 P(m)=\sum_{j=0}^{32}\frac{\binom{2j}j^2}{16^j(j+1)}m^{j+1},
 \qquad A(x)=\sqrt2\pi P((1+x)/2)-3\sqrt{\pi x}.
$$
The binomial lower bound and Wallis integrals used in [the turn estimate](TurnBand.md) yield $A(x)+J\le0$. On $0<x<1$ the following lower bounds hold,
$$
 A(x)\ge-0.00340-0.28504(x-0.59),\qquad
 A(x)\ge 0.00001+0.33468(x-0.73).
$$
For reproducibility, replace $\sqrt2\pi$ by the smaller $4.44287$ and replace $P$ by its tangent at $m=0.795$ or $0.865$, respectively. Bound $3\sqrt{\pi x}$ from above by $a_0+b_0x$ with the respective pairs
$$
 (a_0,b_0)=(2.04218,3.4613),\qquad(2.27158,3.11175).
$$
Indeed $4a_0b_0\ge9(3.141593)$. The two resulting affine functions dominate the stated ones by rational arithmetic at $x=0,1$. In particular $x<0.73$ and $x>0.573$.

If $y\le0.573$, choose $b\in[\sigma,a]$ with $-\cos b=0.573$. For $b\le t\le a$ we have $\sin t\le0.82$. Integrating the derivative of $-(\cos t-\cos a)^{3/2}$ gives
$$
 J\ge\frac4{3(0.82)}(x-0.573)^{3/2}.
$$
With $v=\sqrt{x-0.573}$ and $d=0.28504$, the first affine bound yields
$$
 A(x)+J\ge -0.00340+0.017d-dv^2+\frac{4v^3}{3(0.82)}
 \ge -0.00340+0.017d-\frac{d^3(0.82)^2}{12}>0.
$$
The minimum is attained at $v=0.82d/2$. This contradiction proves $0.573<y<0.73$. The radian bounds follow from $\cos(0.752)>0.73$ and $\cos(0.961)<0.573$, for instance by the alternating cosine expansion through degrees six and eight respectively.

## Scope of verification

The [binomial lower bound](../../SolitonClassification/CrossingSeriesPolynomial.lean), [Wallis integration](../../SolitonClassification/CrossingSeriesWallis.lean), [supporting lines and minimum](../../SolitonClassification/CrossingWindow.lean) and [tail integral](../../SolitonClassification/CrossingTail.lean) have Lean proofs. The last theorem takes the weighted variation bound as input and proves the interval for the cosines. The [radian estimate](../../SolitonClassification/CrossingRadians.lean) has also been [verified](RotationOddVerification.json). The geometric reduction to the weighted variation inequality is a written argument. [Verification record](CrossingWindowVerification.json)
