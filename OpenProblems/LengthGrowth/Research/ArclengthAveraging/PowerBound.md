# A universal power improvement for the length of a closed free elastic flow

Let $X$ be any smooth global free elastic flow of closed immersed plane curves. Write $L$ for length and $E=\frac12\int k^2\,ds$ for bending energy. There is an absolute number $\beta>0$ such that

$$
 L(t)\le C_X(1+t)^{1/2-\beta/4},\qquad
 E(t)\le C_X(1+t)^{-\beta/(6-2\beta)}.                              \tag{1}
$$

There is no smallness, turning number, embeddedness or symmetry assumption. The proof supplies a positive exponent without estimating it numerically. It does **not** reach the conjectural length exponent $1/4$.

This argument uses the localized averaging estimate in [Bending decay by averaging](BendingDecayByAveraging.md), Sections 1–5. We give the details of the passage to a power weight. This is an analytic proof. Any separately formalized statements have the scope specified in the verification notes.

## The radius determined by local energy

Use the periodic lift in arclength at each time. Put $e=k^2/2,\ F=k_{ss}+k^3/2,\ D=\int F^2\,ds$. The kernel $\rho$ of the averaging estimate is comparable on the line to $v(u)=(1+|u|)^{-20}$. Use $\rho_r(s)=r^{-1}\rho(s/r)$ and $A_r=r^2\rho_r*e$. Define
$$
 V_r(x)=r\int_{\mathbb R} v((x-y)/r)e(y)\,dy,\qquad V_{a(x)}(x)=1.
$$
The positive radius $a(x)$ exists and is unique. Indeed $V_r$ increases continuously from zero to infinity and $V_{\lambda r}\ge\lambda V_r$ for $\lambda\ge1$. Here periodicity and nonzero total bending give divergence. The radius varies continuously, with positive lower and finite upper bounds on compact time intervals. Throughout, $A_r\asymp V_r$ with absolute constants. At any $x$,
$$
 A_r(x)\le C r/a(x)\quad(r\le a(x)),\qquad
 A_r(x)\ge c r/a(x)\quad(r\ge a(x)).                                 \tag{2}
$$
For all $y$ the kernel comparison $V_r(y)\le (1+|x-y|/r)^{20} V_r(x)$ gives
$$
 \frac{r}{a(y)}\le C(1+A_r(x))(1+|x-y|/r)^{20}.                     \tag{3}
$$
Indeed $r/a(y)\le V_r(y)$ when $a(y)\le r$.

Let $M$ denote the centered Hardy–Littlewood maximal operator on the lift. For $0<\beta\le1/400$ write
$$
 U=\int e a^\beta\,ds,\quad D_\beta=\int a^\beta F^2\,ds,\qquad
 G=M(a^{\beta/2}|F|).
$$
All integrals without a domain in the global quantities use one period. Thus $\int G^2\,ds\le C D_\beta$. From (3), for every $r>0$,
$$
 r^{\beta/2}d_r^\#(x)\le C(1+A_r(x))^{\beta/2}G(x),\quad
 d_r^\#(x)=\sup_{\ell>0}\frac{1}{1+\ell/r}
   \frac1{2\ell}\int_{x-\ell}^{x+\ell}|F|\,ds.                          \tag{4}
$$
The extra factor $(1+\ell/r)^{10\beta}$ in applying (3) is absorbed by the denominator. No weighted maximal inequality is used.

## Summing the energy balances

Use $J_r=\int r^{-2} f(A_r,\rho_r*T)\,ds$ from the averaging estimate. Set $P_r=f_a(A_r,\rho_r*T)$, where the subscript on $f$ denotes its scalar derivative, and write $\overline P_r=\rho_r*P_r$. Set $\delta=1/100$, $m(u)=\min(u,u^{-1})$. The companion estimate gives
$$
 J_r'=-\int\overline P_r F^2\,ds+\int R_r F\,ds,\quad
 |R_r|\le C m(A_r)^\delta d_r^\#,\quad
 (\overline P_r-1)_+\le C m(A_r)^\delta .                            \tag{5}
$$
By the same kernel comparison, $|\overline P_r|\le1/2$ whenever $r\le c_0 a(x)$ at the evaluation point $x$, for a fixed $0<c_0<1$. To see this, choose a fixed multiple of the kernel radius beyond which the tail mass times $\|f_a\|_\infty+1$ is less than $1/2$. Throughout that neighborhood $A_r$ is below the lower cutoff by (2) and comparison, if $c_0$ is small enough. For $A_r(x)$ large, $P_r=1$ on a neighborhood of radius $c r A_r(x)^{1/20}$, hence
$$
 |1-\overline P_r(x)|\le C(1+A_r(x))^{-19/20}.                        \tag{6}
$$
Both statements hold also for $\overline\chi_r=\rho_r*\chi(A_r/b(\rho_r*T))$, since the same cutoffs apply.

Take the continuous sum
$$
 \mathcal H_\beta=\beta\int_0^\infty r^\beta(E-J_r)\,\frac{dr}{r}.
$$
Fubini gives $E-J_r=\int e(1-\overline\chi_r)\,ds\ge0$. Thus (2), (6) and the small-radius estimate yield $cU\le\mathcal H_\beta\le C U$ with constants uniform in the stated range of $\beta$. All differentiated integrals are justified on compact time intervals. At sufficiently small radii $J_r=0$ uniformly, and at sufficiently large radii $J_r=E$ uniformly, by the smooth bounds and periodicity on such intervals.

The coefficient of dissipation in $-\mathcal H_\beta'$ satisfies, pointwise,
$$
 \beta\int_0^\infty r^\beta(1-\overline P_r)\frac{dr}{r}
 \ \ge\ \left(\tfrac12 c_0^\beta-C\beta\right)a^\beta .
$$
Indeed (2) bounds the negative part integral by a uniform constant times $\beta a^\beta$, since $\beta<\delta$. For the error, combine (4) and (5). Splitting at $r=a(x)$ gives
$$
 \begin{aligned}
 \int_0^\infty r^\beta |R_r|\,\frac{dr}{r}
 &\le C G(x)\int_0^\infty
 r^{\beta/2} m(A_r)^\delta(1+A_r)^{\beta/2}\,\frac{dr}{r}\\
 &\le C G(x) a(x)^{\beta/2}.
 \end{aligned}
$$
On the first part use $C(r/a)^\delta$ for the factors involving $A_r$, on the second use $C(r/a)^{-\delta+\beta/2}$. The latter integral converges uniformly since $\beta\le\delta/4$. Multiplying by $\beta|F|$, integrating in space and applying Cauchy–Schwarz gives a cost at most $C\beta D_\beta$. Choose a single absolute $\beta>0$ sufficiently small. It follows that
$$
 \mathcal H_\beta'\le-\tfrac14 D_\beta,\qquad
 \sup_{t\ge0} U(t)+\int_0^\infty D_\beta(t)\,dt\le C U(0).             \tag{7}
$$

## Length at scale $r$

Choose a smooth scalar function $0\le g\le1$ equal to one on $[0,1]$ and zero on $[2,\infty)$. Put
$$
 \mathcal L_r=\int g(A_r)\,ds.
$$
Two estimates suffice,
$$
 0\le L-\mathcal L_r\le C r^{2-\beta}U,\qquad
 |\mathcal L_r'|\le C\left(r^{2-\beta}D_\beta+
                 r^{-1-\beta/2}\sqrt{L D_\beta}\right).               \tag{8}
$$
For the first, at a point $x$ with $A_r(x)\ge1$, (3) yields
$$
 1\le C A_r(x)(1+A_r(x))^{-\beta}
 \le C r^{2-\beta}\int_{\mathbb R}
    \rho_r(x-y)(1+|x-y|/r)^{20\beta} e(y)a(y)^\beta\,dy .
$$
The kernel on the right has uniformly bounded mass. Integrate on one period.

For the second, first work at unit scale and apply the first variation (1)–(2) of the companion proof to $f(A,B)=g(A)$. Here $P=g'(A),\ Q=0$. Denote the resulting residual by $R^g$. We claim
$$
 |\rho*P|\le C(1+A)^{-\delta},\qquad
 |R^g|\le C(1+A)^{-\delta}(1+d^\#).                                  \tag{9}
$$
We detail the large-stress issue because a mere cutoff on an average need not bound curvature pointwise. At $x=0$ use $h=|W(0)|$, $d=d^\#(0)$ as in the companion proof. When $A(0)$ is above a fixed large threshold, $P=0$ on $|s|\le l_0=c A(0)^{1/20}$ and $g(A(0))=0$. Otherwise put $l_0=0$. This gives the first claim. Whenever $P=0$ on $|s|\le l$ with $l>0$ and $g(A(0))=0$, the barred derivatives in the residual are at most $C(1+l)^{-19}$. The absolute inner integral at $s$ of the kernel variation is at most $C$, since $|\rho'|\le C\rho$ and $A(s)\le2$ on the support of $P$. It is at most $C(1+h+d)(1+|s|)^{-17}$ by the stress increment estimate (8) of the companion proof. Interpolating with exponent $1/4$ on this last bound, then integrating outside $[-l,l]$, gives
$$
 |R^g(0)|\le C\left[h(1+l)^{-19}+\sqrt h(1+h+d)^{1/4}(1+l)^{-13/4}\right].
$$
The same bound holds for $l=0$, including the contribution of the bounded $g$ term. If $h\le C_1(1+d)$, taking $l=l_0$ proves (9). Otherwise take $C_1$ sufficiently large. By the large-stress argument of Section 5 of the companion proof, $A\ge2$ throughout the interval of radius $l_1=c\sqrt{h/d}$. We may take $l=\max(l_0,l_1)$. Absorbing two powers of $1+l$ via $(1+l)^{-2}\le C d/h$ proves (9). The case $d=0$ is absent for closed immersions since constant stress and $\int T\,ds=0$ would give $E=0$.

Under rescaling, the unit length functional is $\mathcal L_r/r$. Thus (9) gives
$$
 |\mathcal L_r'|\le C\int (1+A_r)^{-\delta}
       \left[r^2 F^2+(r^{-1}+r^2d_r^\#)|F|\right]ds .
$$
Apply (3) at $y=x$ to replace $|F(x)|$ by at most $C r^{-\beta/2}(1+A_r(x))^{\beta/2}a(x)^{\beta/2}|F(x)|$. Use (4) on $d_r^\#$. Since $\beta\le\delta$, Cauchy–Schwarz and the maximal inequality prove the second part of (8).

Fix $T_*>0$, and let $L_*=\max_{0\le t\le T_*}L(t)$. Integrate (8) up to a maximizing time, using (7). Then
$$
 L_*\le L(0)+C r^{2-\beta}U(0)
              +C r^{-1-\beta/2}\sqrt{L_* T_* U(0)}.
$$
Absorb $L_*/2$ by Young's inequality and take $r=T_*^{1/4}$. This proves
$$
 L_*\le 2 L(0)+C U(0)T_*^{(2-\beta)/4}.                              \tag{10}
$$

## Decay of energy

Put $H=\max_s k^2/2>0$. We first show $H^3\le C E D$. At a maximizer of $e$ the stress has magnitude $H$ since $k_s=0$. On the forward interval of length $\ell=\min(L,H^2/(64D))$ starting there, the stress stays within $H/8$ of its initial vector. Thus $|k_s|\le9H/8$ there and $\int_I e\,ds\ge c H\ell$. Indeed, if $\ell\sqrt H\le1$, the derivative bound and the initial $|k|=\sqrt{2H}$ give the estimate directly. Otherwise use whole subintervals of length $1/\sqrt H$ covering at least half the interval. Each has average at least $cH$ by the unit-interval argument of Section 3 in the companion proof. If $\ell=H^2/(64D)$ we are done. In the remaining case $E\ge cHL$. Closedness implies $E=\int(W-W(0))\cdot T\,ds\le L^{3/2}\sqrt D$, so $ED\ge E^3/L^3\ge c H^3$.

Since $1=V_{a(x)}(x)\le C H a(x)^2$, (7) yields
$$
 E\le C U(0) H^{\beta/2}\le C U(0) (ED)^{\beta/6}.
$$
Use $E'=-D$ to conclude
$$
 -E'\ge c_\beta U(0)^{-6/\beta} E^{6/\beta-1}.
$$
Integrating proves the energy bound in (1).

## The unresolved exponent

The proof absorbs the $C\beta$ cost in the integrated estimate (5) for a sufficiently small positive $\beta$. Formula (10) would give the fourth-root estimate at $\beta=1$. The integrated dissipation assertion (7) itself fails there, even for a single expanding circle. Its radius satisfies $R(t)^4=R(0)^4+2t$, the averaging radius is a constant multiple of $R$, and $D=\pi/(2R^5)$. Consequently $D_1$ is a positive constant times $R^{-4}$ and its time integral diverges logarithmically. A proof of the endpoint needs a different dissipation estimate.

The [critical dissipation criterion](CriticalScaleDissipation.md) proves that the fourth-root problem is equivalent to bounding the energy loss on regions of low averaged bending separately at each spatial scale. The [critical scale supremum](CriticalScaleEnvelope.md) can increase even near the Bernoulli lemniscate, so a direct monotonicity argument for that supremum cannot suffice.

## Formal verification

* [Absorption after integration in scale](../../LengthGrowth/ActualFlow/AveragedAbsorption.lean) proves the differential inequality for the weighted energy given the pointwise coefficient estimates and the ordinary maximal-function bound.
* [Length on a time interval](../../LengthGrowth/ActualFlow/AveragedLengthBound.lean) and [transfer to evolving curves](../../LengthGrowth/ActualFlow/AveragedFlowTransfer.lean) give the power bound from the differential estimates. The Lean proof applies Young's inequality before comparing two times, using the maximum length on the interval.
* [Energy decay](../../LengthGrowth/ActualFlow/AveragedEnergyDecay.lean) uses the actual curvature, energy and dissipation of a forward immersion. [The averaging radius](../../LengthGrowth/ActualFlow/AveragingRadius.lean) is uniquely determined by the stated real integral. Lean proves its existence, continuity and periodicity, and derives the energy decay exponent under the uniform weighted energy bound.
* [Kernel audit](PowerBoundVerification.json) lists the checked declarations and source hashes. The construction and variation of the geometric averages, the estimates for their coefficients and the integration in scale still use the written proofs. The unconditional theorem in (1) has not been fully formalized.
