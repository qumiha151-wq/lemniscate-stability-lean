# Closed similarity profiles up to the sharp embeddedness threshold

Write $U=L\int k^2\,ds$ and $B_8=4\varpi^*$, the least $U$ of a nonembedded closed planar immersion. The latter constant is about $112.44$. Every smooth closed free-elastic similarity profile with $U\le B_8$ is a circle covered once. This allows rotation, dilation, translation and changes of parameter. At signed turning number $+1$ or $-1$, the conclusion holds up to $U=4\pi^2+74$. For a general free elastic flow of either of those turning numbers, the same initial cap gives $L(t)=O((1+t)^{1/4})$. The only external classification used here is the sharp nonsimplicity inequality and its equality case. [Miura, Theorem 1.1 and the planar equality case](https://link.springer.com/article/10.1007/s00526-023-02559-7)

## What a nondecreasing slice would require

Consider a slice at which $U'\ge0$, where the prime is physical time. Dilate to unit spatial length and orient so that the turning number is $+1$. Put $\mu=2\pi$, $m=\mu^2$, $F=k''+k^3/2$, $u=k-\mu$, $d=\int u^2$, $Q=\int |u'|^2$, $I_4=\int u^4$, and $B=m+d$. All integrals below use arclength on the unit circle. We argue by contradiction with $0<d\le74$. For a similarity this nondecreasing condition holds identically by scale invariance. The physical identities $L'=\int kF$, $(\int k^2)'=-2\int F^2$ give the scale-normalized ball

$$
\|F-\tfrac B4k\|_2\le\tfrac B4\sqrt B .
$$

Testing simultaneously against $4\mu-k$ gives

$$
\int(4\mu-k)F\le\tfrac B4\left(3m-d+\sqrt{(m+d)(9m+d)}\right).
$$

Indeed $\int(4\mu-k)k=3m-d$ and $\int(4\mu-k)^2=9m+d$. Periodicity, $\int F=\frac12\int k^3$ and integration by parts give the exact identity

$$
Q-\tfrac12 I_4=\int (4\mu-k)F-3md-\tfrac32m^2.
$$

Hence $Q+(6/5)md\le I_4/2$. To check the constant, write $t=d/m\in[0,2]$, $s=\sqrt{(1+t)(9+t)}$. The required inequality is $(1+t)(3-t+s)\le6+(36/5)t$. The square of $3+(26/5)t+t^2$ minus $(1+t)^2s^2$ is $t(80+76t-40t^2)/25\ge0$, since $t\le2$. Both quantities being compared are positive.

## Tangent closure suppresses the first curvature frequency

Write the unit tangent as $e^{i(\mu x+f(x))}$ after a constant rotation, with $f$ real, periodic, of mean zero and $f'=u$. Use the Fourier convention $\widehat f(n)=\int f(x)e^{-2\pi i n x}\,dx$. Closure gives $\int e^{i\mu x}e^{if}=0$. The inequality $|e^{iy}-1-iy|\le y^2/2$, from Taylor's formula with integral remainder, implies $|\widehat f(1)|\le\frac12\int f^2$. Let $r=2m|\widehat f(1)|^2/d$, the fraction of curvature variance at frequencies $\pm1$. Parseval gives

$$
0\le r\le1,\qquad
\int f^2\le\frac{d(1+3r)}{4m},\qquad
q:=Q/d\ge m(4-3r),\qquad 32mr\le d(1+3r)^2 .
$$

These inequalities imply $r<1/10$ and $q>145$. For instance $m>197/5$ and the convex function $74(1+3r)^2-32(197/5)r$ is negative at both ends of $[1/10,1]$.

## Interpolation on the two signs

Put $d_\pm=\int u_\pm^2$, $M=\int u_+=\int u_-$ and $\eta=d_+d_-/d^2$. Let $\ell_\pm$ be the lengths of their positive supports. Cauchy gives $M^2/d_++M^2/d_-\le\ell_++\ell_-\le1$, hence $M^2\le d\eta$.

For either of the two nonnegative functions $v=u_\pm$, cut the circle at a zero. It is absolutely continuous with zero endpoints. With $V=\int v^2$, $Q_v=\int |v'|^2$, its fourth moment satisfies $3(\int v^4)^2\le V^3Q_v$. Indeed, setting $G(x)=\int_0^x v^2$, integration by parts gives $\int v^4=-2\int(G-V/2)vv'$ and $\int(G-V/2)^2v^2=V^3/12$. A second application of Cauchy, now to the two signs, yields

$$
3 I_4^2\le (d_+^3+d_-^3)Q=d^3(1-3\eta)Q .
$$

For the independent sharp Nash inequality, let $H=\max v>0$. Integrating $|v'|\sqrt{v(H-v)}$ on both sides of a maximizer and then applying Cauchy gives

$$
Q_v(HM-V)\ge \left(2\int_0^H\sqrt{y(H-y)}\,dy\right)^2
=\pi^2H^4/16 .
$$

Write $s=HM/V$. The polynomial identity $s^4-\frac{256}{27}(s-1)=(s-4/3)^2((s+4/3)^2+32/9)$ now gives $Q_v M^4\ge(16\pi^2/27)V^3$. Adding this over the two signs and using the bound on $M$ proves

$$
q\eta^2\ge (16\pi^2/27)(1-3\eta).
$$

Set $z=\sqrt{q(1-3\eta)/3}$. The fourth moment estimate and force ball imply $2(q+6m/5)\le d z$. The Nash estimate implies $4\pi z\le3q\eta=q-3z^2$. Since $6m/5>47$, $z\ge(q+47)/37$. Thus

$$
3(q+47)^2+37(314/25)(q+47)-37^2q\le0 .
$$

The left side is strictly positive at $q=145$ and has positive derivative thereafter. This proves that every nonconstant slice of turning number $\pm1$ in the stated cap has $U'<0$. The argument proving the precise time bound from nonincrease of $U$ is the energy-dissipation and length-doubling argument of [the earlier sublevel proof](../../../LengthGrowth/Research/BendingSublevel/DefectThirtySix.md). The lower cap at constant curvature is exactly $4\pi^2$. A first-exit argument also handles the nonstrict upper boundary $4\pi^2+74$.

## Other turning numbers and the equality case

When $U<B_8$, the sharp nonsimplicity theorem makes the curve embedded, so its turning number is $\pm1$. To certify $B_8<4\pi^2+74$ independently of an approximate decimal, consider the unit-speed closed-curve candidate with tangent angle $b\sin(2\pi x)+(1/10)\sin(6\pi x)$. The mean sine vanishes by oddness. The mean cosine is positive at $b=0$ and negative at $b=237/100$. At the latter endpoint, the angle equals $(267/100)v-(2/5)v^3$ for $v=\sin(2\pi x)$. The degree-12 Taylor polynomial of cosine is an upper bound on this range. Averaging it yields a rational number less than $-1/1000$ by $\int v^{2n}=\binom{2n}{n}/4^n$. The exact numerator and denominator can be reproduced by [the rational comparison](embedded_threshold.py). A zero of the mean cosine gives a regular closed immersion of turning number zero, hence a nonembedded one. Its bending is $2\pi^2(b^2+9/100)<4\pi^2+74$ by $\pi<22/7$.

At $U=B_8$ either the curve is embedded or it is a classical figure-eight elastica by the equality characterization. The latter curve is reflection symmetric, has inflections, and obeys $F=\lambda k$ for a nonzero constant $\lambda$. It cannot be a similarity profile. Indeed, a reflection would turn an angular rate $b$ into $-b$ while preserving the dilation rate. Both infinitesimal generators would have the same normal projection on the image. This assertion is independent of orientation since the velocity is the vector $-FN$; equality extends across the crossing by continuity along its regular arcs. If $b\ne0$, subtracting the generators produces a nonzero pure rotation, possibly about a different centre, tangent everywhere. The squared radius about that centre would be constant, which excludes the figure-eight. Hence $b=0$. The dilation rate $a$ of a closed free-elastic similarity is positive by the dilation identity and energy dissipation. About its dilation centre the normal support $p$ and tangential support $h$ satisfy $\lambda k=-ap$ and $p'=-kh$. It follows that $k'=(a/\lambda)hk$. Uniqueness for this linear scalar equation forbids the observed inflections.

The stronger periodic-support theorem that an affine dependence of force on curvature forces a circle has also been proved in Lean. [Affine force equality](../../SolitonClassification/AffineForceEquality.lean)

## The least energy of a noncircular profile

There is an attained least value $U_*$ among all noncircular closed similarity profiles, and

$$
B_8<U_*\le36\pi .
$$

Indeed the [energy-cap compactness theorem](../../Pitch/EnergyCappedPitchSpectrum.txt) gives compactness of the dilation-one return data, with noncircular periodic solutions excluded from a neighborhood of both equilibria. Both the length and the curvature integral depend continuously on those data. The Bernoulli lemniscate supplies the upper endpoint. In the polar normalization $r^2=\cos(2\theta)$, each of its four radial branches has $ds=|dr|/\sqrt{1-r^4}$ and $|k|=3r$. Thus $U=144 (\int_0^1 dr/\sqrt{1-r^4})(\int_0^1r^2dr/\sqrt{1-r^4})=36\pi$ by the beta integrals. Compactness and exclusion at $B_8$ give the strict lower bound. Passing to the primitive traversal divides $U$ by the square of the covering multiplicity, so any minimizer is primitive. Since $36\pi<4\pi^2+74$, the one-turn bound excludes turning $\pm1$ throughout the minimizing range. Cauchy excludes $|n|\ge2$. Every such minimizer therefore has turning number zero. The subsequent [two symmetry arguments](../BernoulliComparison/LeastNoncircle.md) identify the minimum as $36\pi$ and the unique minimizing shape as the Bernoulli lemniscate. This last conclusion is a written proof.

The kernel proof [OneTurnThreshold.lean](../../SolitonClassification/OneTurnThreshold.lean) verifies the dimensionless force-ball coefficient, first-band numerical gap, sharp Nash peak polynomial, and the incompatibility of the final scalar estimates. The geometric and interpolation arguments in this note give their hypotheses. The formalized theorem for the earlier smaller cap starts directly from the physical curve. A corresponding end-to-end Lean theorem at the new cap is still pending.
