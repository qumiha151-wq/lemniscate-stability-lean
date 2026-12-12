# Two asymptotic shapes and exact length growth up to normalized bending 4π² + 74

Consider a smooth global free elastic flow of closed immersed plane curves with signed curvature $\kappa$, arclength $s$, and normal velocity $-(\kappa_{ss}+\kappa^3/2)$. Define
$$
 U=L\int\kappa^2\,ds,\qquad
 L_B=4\int_0^1\frac{dr}{\sqrt{1-r^4}} .
$$

**Theorem.** If at some time $U\le4\pi^2+74$, the curve divided by its actual length converges smoothly up to reparametrization. The limit and leading coefficient are determined by the turning number $n$.

| Turning number | Limit of length one | $\displaystyle\lim_{t\to\infty} L(t)/t^{1/4}$ |
|---|---|---|
| $0$ | One Bernoulli lemniscate with crossing at the origin, in one fixed orientation | $30^{1/4} L_B$ |
| $1$ or $-1$ | A once-covered circle centered at the origin | $2^{1/4}\,2\pi$ |

No other turning number is possible. Neither symmetry nor a bound on curvature derivatives is required. For example, the closed Euler figure-eight elastica lies in the first case. Its normalized bending is strictly below that of its limit. The argument does not assume that $U$ decreases in the zero-turn case.

The proof also gives a basin described directly in curvature. With $x=2\pi s/L$, $k=(L/2\pi)\kappa$, normalized Lebesgue measure and $K$ the curvature of the length-$2\pi$ Bernoulli lemniscate, it suffices that $n=0$ and
$$
                 \min_a\|k(\cdot+a)-K\|_2\le 0.325 .                   \tag{1}
$$
This version has no initial bending cap. The theorem addresses a subset of the [length question of Miura and Wheeler](https://arxiv.org/html/2404.12619v3#S1.SS2). General fourth-root growth remains open. The proof below is a written argument with finite rational checks and partial Lean verification.

## 1. Normalized equation

Reset the starting time if necessary. Write $\lambda=L/(2\pi)$, $d\tau=\lambda^{-4}\,dt$, $Y=X/\lambda$, $T=Y_x$, $N=JT$, where $J$ rotates by a positive right angle. Primes denote $x$ derivatives, brackets normalized integration on the $2\pi$ period. Put
$$
 F=k''+k^3/2,\qquad c=\langle kF\rangle,\qquad V=-\mathcal A(kF).
$$
The operator $\mathcal A$ takes the periodic primitive of the mean-subtracted input and fixes its mean to zero. In particular $\mathcal A^*=-\mathcal A$. Use the tangential speed $V$ before subtracting the dilation. Indeed $V'=c-kF$ preserves $|Y_x|=1$ and the remaining freedom to translate the arclength origin fixes the mean of $V$. The length variation and Frenet equations give
$$
 \partial_\tau\log\lambda=c,\qquad Y_\tau=-FN+VT-cY,\qquad
 T_\tau=(-F'+Vk)N,\qquad k_\tau=-F''+(Vk)' .                         \tag{2}
$$
In particular $U=4\pi^2\langle k^2\rangle$ and the turning number $\langle k\rangle$ is constant.

## 2. Contraction without differentiating a minimizing phase

Assume $n=0$. Take the mean-zero reference angle $B$ from [the entry estimate](Initial.md), so $K=B'$. In the unit radial normalization $r^2=\cos(2\phi)$, signed curvature has magnitude $3|r|$ and the signed radial coordinate solves $r_s^2=1-r^4$. Put $b=L_B/(2\pi)$. On rescaling to the period $2\pi$ we obtain
$$
 K''=-2K^3/9,\quad (K')^2+K^4/9=9b^4,\quad
 F_0=5K^3/18,\quad V_0=5KK'/6,\quad c_0=(15/2)b^4.
$$
Thus $F_0'=KV_0$, $V_0'=c_0-KF_0$ and $\langle V_0\rangle=0$. In particular $K$ is stationary in (2).

Let $D(\tau)$ denote the square of the left side of (1). At a time of interest fix a minimizing shift and translate $k$ by it. Use $h=k-K$, $R=\|h\|_2=\sqrt D$, $P=\mathcal A(Kh')$, $H=(h^2-R^2)/2$. Differentiating with respect to the shift and integrating by parts gives $\langle h K'\rangle=0$. The angle of the shifted tangent differs from $B+\mathcal A h$ by a constant, so closure gives $\langle e^{\mathrm i(B+\mathcal A h)}\rangle=0$.

Use this fixed shift for nearby times. Its squared distance $f$ touches $D$ from above. Twice integrating by parts in (2) and using skew-adjointness gives
$$
 -\tfrac12 f'_{\rm time}
 =\left\langle [h''+k\mathcal A(kh')]F\right\rangle
 =\left\langle [h''+(K+h)(P+H)] [h''-2K^3/9+(K+h)^3/2]\right\rangle .
$$
The linear term is $\langle(h''+KP)F_0\rangle=0$. Indeed the derivative of $h'F_0-PV_0$ equals this integrand plus $\langle Kh'\rangle V_0-c_0 P$, whose added terms have zero means. The remaining five homogeneous terms are precisely $Q_2,Q_3$ in the [spectral bounds](SpectralBounds.md) and $Q_4,Q_5,Q_6$ in the [higher-order estimate](Quartic.md). With the same weight $W$ in both notes, for $R\le0.325$ they satisfy
$$
 Q_2\ge W,\qquad |Q_3|\le2.10RW,\qquad Q_4+Q_5+Q_6\ge-0.262W,\qquad W\ge15R^2 .
$$
Thus $-\tfrac12 f'_{\rm time}\ge W/20$ and the upper right derivative of $D$ is at most $-3D/2$ while $D\le0.105625$.

The minimum is locally Lipschitz in time because the phase space is compact and the time derivatives for fixed phases are locally uniformly bounded. At the boundary its upper contact has strictly negative derivative. The sublevel is forward invariant by continuity and this right-hand estimate, also for initial equality. Integrating the inequality almost everywhere gives
$$
                  D(\tau)\le D(0)e^{-3\tau/2}.                          \tag{3}
$$
For $U(0)\le4\pi^2+74$, the [entry proof](Initial.md) gives $\sqrt{D(0)}<0.324$. In particular $\|k\|_2\le\sqrt{9/\pi}+0.325<2.025$ at every time, since the reference has $U=36\pi$ by [the beta integral](../../../SolitonClassification/Research/BernoulliComparison/LeastNoncircle.md).

## 3. The one-turn case

Cauchy–Schwarz gives $4\pi^2 n^2\le U$. If $|n|=1$, the [one-turn inequality](../../../SolitonClassification/Research/LowBending/OneTurnThreshold.md) gives strict decrease of $U$ at every nonconstant slice with $U\le4\pi^2+74$. This uses the instantaneous force inequality and closure only. The initial cap is preserved by the strict inequality at its upper boundary. This case also supplies a uniform $L^2$ bound on $k$.

## 4. Uniform smoothness in normalized time

We detail this step to justify passage to a limit without a hypothesis about derivatives or the duration of the normalized clock. Equation (2) becomes
$$
 k_\tau=-k''''-\tfrac52(k^2k')'+\big[k\mathcal A((k')^2-k^4/2)\big]' .
$$
For an integer $m\ge1$ put $J_m=\|\partial_x^{m+2} k\|_2$. With the established bound on $\|k\|_2$, interpolation on the fixed circle gives
$$
 \|\partial_x^j k\|_p\le C_m(1+J_m^{(j+1/2-1/p)/(m+2)}),
 \qquad 0\le j\le m+1,\quad 2\le p\le\infty .
$$
For $p=2$ this follows by Hölder on Fourier coefficients. For $p=\infty$ use the one-dimensional estimate $\|u\|_\infty^2\le\|u\|_2^2+C\|u\|_2\|u'\|_2$. Interpolate for the intermediate values.

Test after $m$ derivatives with $\partial_x^m k$ and integrate by parts once on each nonlinear term. Products where no primitive remains contain four factors with total derivative order $2m+2$, or six with order $2m$. Use the same Hölder exponent as the number of factors. When just one derivative hits the primitive, the subtracted mean gives a product of two integrals. Apply the same Hölder exponent to the factors in both integrals, using the unit total measure. The largest power of $J_m$ obtained is $(2m+3)/(m+2)<2$. With the primitive undifferentiated use its supremum bound $C(\|k'\|_2^2+\|k\|_4^4)$ and the $L^2$ norms of derivatives of orders $m+1,m$ on the other two factors. The same exponent suffices. Absorption gives
$$
 \partial_\tau\|\partial_x^m k\|_2^2\le -J_m^2+C_m .
$$
Since $J_m\ge\|\partial_x^m k\|_2$, all these norms are uniformly bounded. In particular $c$ is bounded. A finite terminal $\tau$ would keep $\lambda$ bounded above, contradicting $t\to\infty$ because $dt/d\tau=\lambda^4$. Hence the normalized clock is infinite. The bounds also give smooth spatial precompactness.

## 5. The limiting orientation, center and length

In the zero-turn case, interpolation of (3) with the uniform high derivative bounds gives exponential convergence in each $C^m$ to the orbit of $K$. There is a unique minimizing phase modulo $2\pi$ at sufficiently late times. Indeed $K$ has nonzero first harmonic, so distinct shifts outside any neighborhood of zero have positive separation from $K$ by compactness. Near a minimizing shift the second derivative of the squared distance is uniformly positive by smooth closeness and $\|K'\|_2>0$. This also gives a smooth late phase $a(\tau)$ by the implicit function theorem. Differentiating $\langle k(\cdot+a)K'\rangle=0$ yields
$$
 a'(\tau)=-\frac{\langle k_\tau(\cdot+a) K'\rangle}
                   {\langle k'(\cdot+a) K'\rangle}.
$$
The denominator tends to $\|K'\|_2^2$. The numerator decays exponentially by (2) and stationarity at $K$. Thus the shift converges. The mean tangent angle of the unshifted solution has derivative $\langle Vk\rangle$, exponentially small because $\langle V_0 K\rangle=0$. The tangent therefore converges smoothly in one fixed orientation.

For $|n|=1$, the nonnegative quantity $-U_\tau$ is integrable. Along a sequence tending to infinity it tends to zero. Pass to a smoothly convergent subsequence of curvatures. The limit has the same winding and closure, by integrating curvature to recover the tangent up to rotation. The rate computed from (2) is continuous under this convergence, so the strict inequality in Section 3 forces constant limiting curvature $n$. Hence $\lim U=4\pi^2$. Since $\|k-n\|_2^2=U/(4\pi^2)-1$, smooth precompactness gives smooth convergence of curvature along the full trajectory. A shift of the parameter absorbs any angular phase for a circle.

Finally $Z=\langle Y\rangle$ satisfies $Z_\tau=\langle VT\rangle-cZ$, since $FN=(k^2 T/2+k'N)'$. In the circle case $V\to0$. For Bernoulli the limiting $V$ is odd and the tangent even after a common shift, so the forcing tends to zero as well. We have $c\to1/2$ or $c\to c_0>0$, respectively. Thus $Z\to0$ and integrating $Y_x=T$ gives the asserted limit, with Bernoulli crossing at its center by central symmetry. Since $d(\lambda^4)/dt=4c$, taking time averages gives the two leading coefficients in the table.

**Consequence for similarity profiles.** A closed similarity profile in this energy range has constant normalized shape. The two limits above force it to be the circle or the Bernoulli lemniscate. In the zero-turn case (3) already implies this directly because $D$ is invariant under similarities and parameter shifts. This gives an independent route to [the least noncircular profile](../../../SolitonClassification/Research/BernoulliComparison/LeastNoncircle.md).

## Verification scope

The [cubic module](../../LengthGrowth/ActualFlow/BernoulliCubic.lean) formalizes the cyclic weighting and the scalar combination of the two column bounds. The [quartic module](../../LengthGrowth/ActualFlow/BernoulliQuartic.lean) proves the bound $-0.262W$ from the convolution and pointwise estimates. The [expansion](../../LengthGrowth/ActualFlow/BernoulliExpansion.lean) checks the six terms, the linear flux identity, and absorption given the stated estimates. The [barrier](../../LengthGrowth/ActualFlow/BernoulliBarrier.lean) transfers the upper-contact and bending estimates to a fourth-root bound for a forward immersion. The [audit](BernoulliBallVerification.json) gives the source hashes.

The construction of these estimates on the actual normalized curve, the entry argument, the full Fourier bounds and the final smooth convergence still use written mathematics. The two small arithmetic programs check the fixed numerical inequalities. The complete theorem does not yet have an end-to-end Lean proof.
