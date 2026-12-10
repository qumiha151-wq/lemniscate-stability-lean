# Angular constraints on the least-energy range

Every smooth closed plane immersion of turning number zero satisfies
$$
U=L\int k^2\,ds\ \ge\ \pi^4.
$$
This follows by lifting the tangent angle to a periodic real function, subtracting its average, and applying $x^2+\pi\cos x\ge\pi^2/4$ and periodic Wirtinger. The primitive tangent field is closed, so its mean cosine vanishes after any constant rotation. [Physical angular lower bound](../../SolitonClassification/ZeroTurnAngleFloor.lean)

As a consequence, the defect-47 circle classification in Lean applies to every closed similarity profile. The input is the physical Frenet curve, its similarity equation and its normalized bending cap $U\le4\pi^2+47$. Turning number zero contradicts the displayed inequality and absolute turning number at least two would require $U\ge16\pi^2$. [All turning numbers](../../SolitonClassification/JointAllTurnsRigidity.lean)

There is a further constraint throughout the minimizing range $U\le36\pi$ for a curve of turning number zero. Use the coordinate $t=2\pi s/L$, let $\langle\cdot\rangle$ denote its normalized integral, and translate $t$ so that the first harmonic of the centered real tangent angle is $R\sin t$, with $R\ge0$. Write $\theta=R\sin t+g$ after a rigid rotation, with $g$ supported at frequencies $|n|\ge2$. Then
$$
R>\frac{11}{5},\qquad
\frac{\text{curvature energy at }n=\pm1}{\text{total curvature energy}}
>\frac{121\pi}{450}>0.844 .
$$
In particular every minimizer in the noncircular closed similarity class satisfies these inequalities by its previously established turning number and energy range. The estimates alone allow other profiles besides the Bernoulli lemniscate.

Indeed write $D=\langle |g'|^2\rangle=U/(4\pi^2)-R^2/2$. Thus $D\le9/\pi-R^2/2$ and $\langle g^2\rangle\le D/4$. Expand $\cos(R\sin t+g)$ to first order in $g$, with remainder bounded by $g^2/2$. From its zero mean and Fourier Cauchy–Schwarz it follows that
$$
J_0(R)\le \sqrt{D H(R)}+D/8,\qquad
H(R)=2\sum_{\substack{n\ge3\\ n~\text{odd}}}\frac{J_n(R)^2}{n^2}.
$$
Here $\sin(R\sin t)=2\sum_{n\ge1,\ n\text{ odd}}J_n(R)\sin(nt)$, so only the indicated terms pair with $g$. This identity and $\langle\cos(R\sin t)\rangle=J_0(R)$ follow by expanding $\exp[(R/2)(e^{it}-e^{-it})]$ in absolutely convergent power series.

Suppose $0\le R\le11/5$. The alternating series through degree ten bounds $J_0(R)$ from below. For the other side, the alternating series for $J_3$ gives
$$
0\le J_3(R)\le \frac{R^3}{48}\left(1-\frac{R^2}{16}+\frac{R^4}{640}\right).
$$
For odd $n\ge5$, bound $|J_n(R)|/n$ by its first-term envelope $(R/2)^n/(n!\,n)$. The ratio of successive odd envelopes is at most $(11/10)^2/42<1/30$, hence their squared sum is at most twice the squared envelope at $n=5$. These estimates imply
$$
H(R)\le 2\left[\left(\frac{R^3}{144}(1-R^2/16+R^4/640)\right)^2+2(R^5/19200)^2\right].
$$
A rational interval computation on the 2,200 consecutive intervals of width $1/1000$ proves that $J_0(R)-D/8$ is positive and its square exceeds $DH(R)$ on each interval. It uses $\pi>157/50$ and bounds each monomial by its endpoint with the appropriate sign. The least certified squared margin exceeds $21/100000$. This contradicts tangent closure. Finally the fractional curvature energy at the first pair is $(R^2/2)/(U/(4\pi^2))$, giving the stated bound. The exact interval computation is supplied separately from the kernel-checked angular lower bound. [Rational interval computation](zero_turn_band.py)
