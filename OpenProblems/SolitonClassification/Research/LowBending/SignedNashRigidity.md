# Circle classification from the sharp signed Nash inequality

Let $U=L\int k^2\,ds$ for a regular closed planar immersion. The following two statements have Lean proofs starting from the closed Frenet curve and the physical similarity equation.

* If $U<\pi^4$ then the profile is a once-covered circle.
* If the signed turning number is $+1$ or $-1$, the same conclusion holds for $U\le C=(57069/5000)\pi^2$, approximately $112.64969$. At any nonconstant flow slice with this turning and $U\le C$, the physical derivative $U'$ is strictly negative.

[All turning numbers](../../SolitonClassification/NashAllTurnsRigidity.lean), [once-turning profiles](../../SolitonClassification/NashOneTurnRigidity.lean) and [the physical rate inequality](../../SolitonClassification/NashPhysicalThreshold.lean)

The second cap is the energy upper bound for the explicit nonsimple comparison immersion in the [earlier calculation](OneTurnThreshold.md). It is strictly larger than the sharp nonsimplicity threshold $B_8=4\varpi^*$. As a result, the once-turning part needed for classification up to $B_8$ is now completely formalized, including both functional inequalities and the Frenet argument. The use of Miura's nonsimplicity theorem and its equality case to cover all turning numbers at $B_8$ is still a written argument. The once-turning interval $C<U\le 4\pi^2+74$ still uses the additional angular Fourier argument in the earlier calculation.

## Function estimates

Let $u$ be continuously differentiable, real and periodic with period $L$, zero mean and positive variance. Write $p=\max(u,0)$, $n=\max(-u,0)$, $A=\int p^2$, $D=\int n^2$, $M=\int p=\int n$ and $Q=\int |u'|^2$. Lean proves directly that
$$
M^2(A+D)\le L A D,\qquad
\frac{16\pi^2}{27}(A^3+D^3)\le M^4 Q.
$$
For the first estimate, test Cauchy–Schwarz on $D p+A n$ and use $p n=0$. For the second, cut at a zero of $u$. At a maximum $u(z)=H>0$ use the test function $\sqrt{p(H-p)}$ up to $z$ and its negative after $z$. Its value at $z$ is zero, so the test remains continuous. Its inner product with $u'$ equals twice the semicircle area $\int_0^H\sqrt{y(H-y)}\,dy=\pi H^2/8$. Its squared norm is $HM-A$. The negative lobe supplies an orthogonal test with the corresponding minimum height. Projection onto both tests and $s^4\ge (256/27)(s-1)$ give the second estimate. This proof allows multiple sign components and nonsimple zeros. [Periodic theorem](../../SolitonClassification/SharpNashPeriodic.lean), [two-test projection](../../SolitonClassification/SharpNashPair.lean) and [semicircle test](../../SolitonClassification/SharpNashLobe.lean)

## The curvature estimate

Normalize to $L=1$ and set $m=4\pi^2$, $u=k-2\pi$, $d=\int u^2>0$, $I=\int u^4$ and $q=Q/d$. If $U'\ge0$, the joint force test and $d/m\le2$ give $Q+(61/50)md\le I/2$. Indeed, after squaring, the coefficient calculation reduces to
$$
\frac{t}{625}(1700+1384t-1100t^2)\ge0,\qquad 0\le t\le2.
$$
The quadratic factor equals $34t+850(2-t)+1100t(2-t)$. Set $z=I/d^2$. The split fourth-moment inequality and the two estimates above yield
$$
3z^2+4\pi z\le q,\qquad
2\bigl(q+(61/50)m\bigr)\le d z.
$$
In the comparison-curve sublevel, $d\le(37069/5000)\pi^2<(233/10)\pi$. Substitution in the last two inequalities contradicts $6(z-51\pi/40)^2\ge0$. This establishes the rate inequality directly and uses no angular Fourier estimate. For the first all-turning statement, the zero-turn bound $U\ge\pi^4$ and Cauchy's bound $U\ge16\pi^2$ for two or more turns exclude the remaining turning numbers. [Homogeneous combination and scalar estimates](../../SolitonClassification/ThresholdWithoutFirstBand.lean)
