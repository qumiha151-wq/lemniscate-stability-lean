# Curvature spectrum at a growing energy–length product

For a smooth closed free elastic flow write \(L\) for length, \(E=\frac12\int k^2ds\), \(F=k_{ss}+k^3/2\), \(D=\int F^2ds\), and \(q=\sqrt{2EL}\). In unit-period arclength \(x=s/L\), set
\[
 u=Lk/q,\qquad w=u_{xx}/q^2+u^3/2,\qquad
 H=\sum_{n\in\mathbb Z}|n||\widehat u(n)|^2,\qquad G=q^{-2}\int_0^1u_x^2\,dx .
\]
All integrals below use unit-period Lebesgue measure unless stated otherwise. In particular \(\|u\|_2=1\), and \(\int u=2\pi m/q\) for the fixed signed turning number \(m\).

**Theorem.** On any sequence of slices of one flow with \((EL)'\ge0\) and \(q\to\infty\), one has \(H\ge c\log q\) eventually, where \(c>0\) is an absolute constant. Thus the exact fourth-root upper bound holds if \(H=o(\log q)\) along growing high records. The order \(\log q\) of this obstruction cannot be increased for arbitrary initial immersions of the same turning number, even on initial slices with strictly positive product derivative.

There is also a conclusion under much larger spectral bounds. Suppose on all sufficiently high slices of positive product derivative, beyond some finite time, \(H\le Cq^\alpha\) with \(0\le\alpha<2/3\). Then \(E(t)\to0\) and
\[
 d=\min\{2(1-\alpha)/3,\,1-3\alpha/2\},
 \qquad L(t)=O\big((1+t)^{1/4}(1+\log(1+t))^{1/d}\big).
\]
Even \(H=o(q^{2/3})\) on the same slices implies \(E(t)\to0\) and \(L(t)=O_\eta((1+t)^{1/4+\eta})\) for every \(\eta>0\). In particular, if the limiting energy is positive, the flow has a sequence of growing slices with \(q\to\infty\) and \(H\ge c q^{2/3}\) for an absolute \(c>0\). The general fourth-root bound still requires control of the spectrum or a different argument for actual trajectories.

## Exact instantaneous identities

Put \(A=\int uw\), \(B=\int w^2\), and \(m_j=\int u^j\). Physical differentiation of length and energy gives
\[
 L'=q^4L^{-3}A,\quad E'=-q^6L^{-5}B,\quad (q^2)'=q^6 L^{-4}(A-2B).
\]
Since \(A^2\le B\), a growing slice has \(0\le A\le1/2\) and \(B\le1/4\). Periodic integration by parts yields \(A=m_4/2-G\). Consequently
\[
 0\le \int(u^2-1)^2=m_4-1\le 2G,\qquad 1/2-G\le A\le1/2,\qquad 0\le A-2B\le G.
\]
The last statement follows from \(A-2B\le A(1-2A)\le G\). The first two bounds also hold on any slice with \(B\le1/4\), except for the nonnegativity of \(A\). These estimates are independent of a geometric compactness argument.

## Estimates from the half-order norm

The endpoint Sobolev embedding \(H^{1/2}(\mathbb T)\hookrightarrow L^p(\mathbb T)\) for each fixed finite \(p\) gives \(\|u^3\|_2\le C(1+H)^{3/2}\). For example, each dyadic band \(|n|\asymp N\) has supremum norm at most \(C\sqrt N\) times its \(L^2\) norm by Cauchy–Schwarz. Interpolating with \(L^2\) bounds its \(L^p\) norm by \(CN^{-1/p}\sqrt H\) for \(p\ge2\); summing the geometric series proves the embedding. On \(B\le1/4\),
\[
 \|u''\|_2\le Cq^2(1+H)^{3/2},\qquad
 G^3\le C q^{-6}H^2\|u''\|_2^2 .
\]
The second estimate is weighted Hölder on the Fourier coefficients, writing \(2=(2/3)1+(1/3)4\). In particular \(G\le C q^{-2/3}(1+H)^{5/3}\).

For a stronger estimate, let \(z=(|u|-2)_+\). Its half-order seminorm is at most \(C\sqrt H\), since truncation is 1-Lipschitz in the difference-quotient integral. Equivalence of the squared seminorm with \(H\) follows directly from Parseval: the coefficient of a nonzero frequency \(n\) in \(\int_0^1a_u(h)h^{-2}dh\) lies between two positive absolute multiples of \(|n|\), by substitution \(v=|n|h\), with \(a_u\) defined below. Also \(\int z^4\le\int(u^2-1)^2\le2G\).

A smooth Fourier cutoff at frequency \(N\ge1\) gives \(\|z_{\le N}\|_6\le CN^{1/12}\|z\|_4\) by the convolution kernel estimate and \(\|z_{>N}\|_6\le CN^{-1/6}\sqrt H\) by \(H^{1/3}\hookrightarrow L^6\). Choose \(N=\max(1,(\sqrt H/\|z\|_4)^4)\), with the zero function handled separately. Thus \(\|z\|_6^6\le C\|z\|_4^4(H+\|z\|_4^2)\). Since \(\|z\|_4^2\le\|u\|_4^2\le C(1+H)\) and \(|u|\le2+z\), this proves
\[
 m_6\le C[1+(1+H)G].
\]
Using \(\|u''\|_2^2\le Cq^4(1+m_6)\) gives \(G^3\le Cq^{-2}H^2[1+(1+H)G]\). Taking the larger of the two terms on the right gives
\[
 G\le C(q^{-1}H)^{2/3}+Cq^{-1}H\sqrt{1+H}.
\]
Thus under the power hypothesis \(G\le C_d q^{-d}\) for the exponents in the theorem.

## The logarithmic obstruction

Suppose \(q\) is high and \(H\le\log q\); otherwise the bound already holds. For \(g=\operatorname{sgn}(u)\), choosing either sign at zeros, set \(\delta=\int|u-g|^2\). Then \(\delta\le2G\le Cq^{-2/3}(1+\log q)^{5/3}\). For large \(q\), \(|\int g|\le|\int u|+\sqrt{\delta}\le1/2\).

Write \(a_f(h)=\int|f(x+h)-f(x)|^2dx\). The function \(a_g/4\) is a symmetric-difference measure, so \(a_g(nh)\le n a_g(h)\) for every positive integer \(n\). Further,
\(\int_0^1 a_g(t)dt=2(1-(\int g)^2)\ge3/2\), \(0\le a_g\le4\), and \(a_g(h)\le2a_u(h)+8\delta\). Thus for \(J=[1/16,1]\) and \(n\le 1/(32\delta)\),
\[
 \int_{J/n} a_u(h)h^{-2}dh
 \ge \tfrac12\int_J a_g(t)t^{-2}dt-4n\delta\int_J t^{-2}dt .
\]
Taking the smaller range \(n\le1/(256\delta)\) makes the right side at least \(5/8-60/256>1/4\). The intervals for \(n=16^j\) have disjoint interiors. Finally \(\int_0^1 a_u(h)h^{-2}dh\le C H\) by Parseval and \(|e^{2\pi inh}-1|\le\min(2,2\pi |n|h)\). Summation yields \(H\ge c\log(1/\delta)-C\ge c'\log q\). If \(\delta=0\), continuity would force \(u\) to be a constant sign, contradicting its small mean.

Under failure of the fourth-root upper bound, the published single-flow equivalence between that upper bound and bounded \(EL\) supplies arbitrarily high attained records of \(EL\). Differentiating from the left gives nonnegative product derivative there. This proves the sublogarithmic criterion.

## Energy decay and length

Use the energy clock \(\xi=\log(E(0)/E(t))\); \(D>0\) follows from the dilation virial on a closed immersion. At growing high slices \(A\ge1/2-G\ge1/4\) eventually and
\[
 0\le d(\log q)/d\xi=A/(4B)-1/2\le (1-2A)/(4A)\le2G .
\]
It follows that \(d(q^d)/d\xi\le 2d C_d\) whenever \(q\) is large and increasing; the same upper bound holds at a nonincreasing slice. Integration on each connected excursion above a fixed threshold yields \(q(t)^d\le C(1+\xi(t))\), including all lower slices after adjusting the constant. If \(E_\infty>0\), the clock is bounded, so \(q\) is bounded. The single-flow equivalence then gives \(E(t)=O((1+t)^{-1/4})\), a contradiction. Hence \(E_\infty=0\).

Since \(EL\ge2\pi^2\), the known universal linear length bound gives \(\xi(t)\le C+\log(1+t)\). For \(L(t)>2L(0)\), take a time \(s\le t\) with \(L(s)=L(t)/2\). The true inequality \((L')^2\le2ED=-(E^2)'\) implies \(L(t)/2\le\sqrt{t-s}E(s)\) by time Cauchy–Schwarz. Since \(E(s)=q(s)^2/L(t)\), \(L(t)\le\sqrt2\,t^{1/4}q(s)\), proving the asserted estimate.

If \(H=o(q^{2/3})\), the bound instead gives \(G=o(1)\). For every \(\epsilon>0\), integration along high excursions gives \(\log q\le C_\epsilon+\epsilon\,\xi\). The energy and length arguments above give \(E_\infty=0\) and the stated fourth-root-plus-\(\epsilon\) bound. If \(H\le c q^{2/3}\) eventually on all growing high slices, the same estimate gives \(G\le1/4\) for sufficiently small absolute \(c\). Then \(d(\log q)/d\xi\) is uniformly bounded there. Bounded \(\xi\) would bound \(q\), which again contradicts \(E_\infty>0\). This yields the claimed necessary spectral escalation on a positive-limit orbit.

## A linear spectral obstruction when the force is small

In fact there is a universal \(c>0\) such that every smooth periodic profile with \(\int u^2=1\), \(q\ge 32\), satisfies
\[
                          H/q+B\ge c.                                      \tag{1}
\]
For a sequence of positive limiting energy and unbounded \(q\) on an actual flow, there must therefore be growing slices with \(H\ge cq/2\) arbitrarily high. Indeed, if \(B\ge c/2\) on all sufficiently high growing slices, \(d\log q/d\xi\le1/(4\sqrt{B})\) there. A bounded energy clock would then bound \(q\). A bounded \(q\) is itself inconsistent with positive limiting energy by the quarter-length equivalence.

Here are the details of the covering and force argument for (1). On the compact set \(S=\{|u|\ge1/2\}\) let \(M=(u^4+4(u_x/q)^2)^{1/4}\). At each center \(x\in S\) take the circular interval \(I_x\) of radius \(r_x=1/(qM(x))\le1/16\). The closed and open versions have the same integrals. Select a finite or countable cover of \(S\) of multiplicity at most five using only these intervals as follows. Order the radii into decreasing dyadic classes. In each class, repeatedly select a center still uncovered by the previously chosen closed intervals, and cover all centers in the chosen interval. There are finitely many classes and choices because \(1/(q\max M)>0\); in one class the selected points are separated by its positive lower radius. If intervals contain a point \(y\), unwrap them about that point. Two centers on the same side of \(y\) from different classes are impossible: their distance is at most the larger radius, and the larger was selected first. Within a class with radii in \((a,2a]\), the same-side centers lie in a segment of length \(2a\), are separated by more than \(a\), and hence number at most two. Allowing a center at \(y\) gives multiplicity at most five. This directly covers the entire mass on \(S\), without enlarging intervals.

On a selected \(I=I_x\), write \(m=M(x)\), rescale \(v(z)=u(x+rz)/m\), \(-1\le z\le1\), and put \(f(z)=w(x+rz)/m^3\). Then \(v''+v^3/2=f\), \(v(0)^4+4v'(0)^2=1\), and \(\|f\|_2^2=W/(rm^6)\) with \(W=\int_I w^2\). The amplitude \(P=(v'^2+v^4/4)^{1/2}\) satisfies \(|P(z)-P(0)|\le\int_{-1}^1|f|\), by differentiating \((P^2+\epsilon)^{1/2}\) and passing to the limit. Thus \(\int_{-1}^1v^2\le C(1+\|f\|_2)\) without a pointwise force hypothesis.

Choose a fixed small \(\eta>0\). If \(\|f\|_2>\eta\), then \(1+\|f\|_2\le C_\eta\|f\|_2^2\), so \(\int_Iu^2\le C_\eta rm^2\|f\|_2^2=C_\eta W/m^4\le16C_\eta W\). If \(\|f\|_2\le\eta\), the preceding amplitude bound controls both \(v\) and \(v'\) uniformly. By the integral equation and Grönwall, \(v\) differs uniformly by \(C\eta\) from the exact unforced solution of the same central data on \([-1,1]\). The central data form a compact set, and every corresponding unforced solution is nonconstant (the only constant equilibrium is zero). The double integral \(\int_{[-1,1]^2}|v_0(z)-v_0(z')|^2dzdz'\) therefore has a strictly positive minimum on this set. Taking \(\eta\) sufficiently small gives a fixed lower bound also for \(v\). Since \(|z-z'|\le2\),
\[
 H(I):=\int_{I^2}\frac{|u(y)-u(y')|^2}{|y-y'|^2}\,dy\,dy'\ge c_0 m^2 .
\]
The denominator uses distance in the unwrapped short interval. On these good intervals \(\int_Iu^2\le Crm^2=Cm/q\le C'H(I)/q\), since \(m\ge1/2\). Finally \(\sum_I H(I)\le5\int_{\mathbb T^2}|u(y)-u(y')|^2/\operatorname{dist}(y,y')^2\,dy\,dy'\le C H\) by multiplicity and the Fourier difference formula, and \(\sum_I W\le5B\). Summing over both classes bounds \(\int_Su^2\ge3/4\) and proves (1).

## Sharp order on growing slices

Use the established [smooth fixed-wall examples](../FiniteSignChanges/FiniteSignStaticSharpness.md). In their original arclength coordinate, the curvature is \(+1\) or \(-1\) on growing plateaus, with a fixed collection of smooth nonconstant pieces, and the full period \(P\asymp q\). Thus the unit-period RMS profiles have uniformly bounded total variation and \(\int|u'|^2=O(q)\). For \(1\le|n|\le q\) the BV bound gives \(|\widehat u(n)|\le C/|n|\). For \(|n|>q\), bound \(|n|\le n^2/q\). These give \(H\le C(1+\log q)\) while \((EL)'>0\) and \(q\to\infty\) over the family. This leaves open the accumulation of such profiles along a single long-time trajectory.

## Verification

Lean proves the normalized fourth-moment inequality at actual growing slices, the dissipation-scale deficit estimate in terms of the actual arclength curvature-gradient integral and the implication from power decay of the gradient ratio on high, low-dissipation slices to logarithmically corrected fourth-root length growth and vanishing energy. The Fourier estimates, sign argument, oscillator covering and growth-slice time estimates are written proofs above. [True-flow gradient estimate](../../LengthGrowth/ActualFlow/CriticalCurvatureSpectrum.lean) · [Fourth-moment defect](../../LengthGrowth/ActualFlow/CurvaturePhaseDefect.lean) · [Cumulative kernel verification](CriticalCurvatureVerification.json)
