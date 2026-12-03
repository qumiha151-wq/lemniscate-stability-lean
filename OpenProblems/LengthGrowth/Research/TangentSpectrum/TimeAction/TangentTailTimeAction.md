# Vanishing time action of the high-frequency tangent tails on a single free elastic flow

Let $X$ be one smooth global closed immersed planar free elastic flow. Use the convention $X_t^\perp=-FN$, $F=k_{ss}+k^3/2$, and put
$$
E=\tfrac12\int k^2ds,\quad D=\int F^2ds=-E',\quad
L=\int ds,\quad U=EL,\quad M=\|k\|_\infty,\qquad
J=\int(k_s^2+k^4)ds .
$$
In fractional arclength $u=s/L\in\mathbb R/\mathbb Z$, let $c_n$ be the Fourier coefficients of the complex unit tangent $T$. Write $\omega_n=2\pi n$. Fix a smooth nondecreasing cutoff $0\le\chi\le1$ that vanishes on $(-\infty,1]$ and equals one on $[2,\infty)$. For $W\ge1$ and $\sigma\in\{+1,-1\}$ define
$$
S_W^\sigma=\sum_{\sigma n>0}|\omega_n|^{1/2}
              \chi(|\omega_n|/W)|c_n|^2,\qquad
\tau(t)=\int_0^t\frac{\sqrt{EJ}}L\,dr .
$$
For the full half-order tangent energy put $H_W^\sigma=\sum_{\sigma n>0}|\omega_n|\chi(|\omega_n|/W)|c_n|^2$. In ordinary physical time one has
$$
 \boxed{\displaystyle
 B_1(W):=\int_0^\infty\sup_{V\ge W,\,\sigma=\pm1}
                       |\partial_t H_V^\sigma|^{3/2}dt
                     \longrightarrow0\quad(W\to\infty).}            \tag{A}
$$
If the fourth-root length bound fails, both signed half-order tails exceed $U(t_j)^{1/3}/128$ on two-sided physical intervals about increasing records $t_j$, with the cutoffs tending to infinity. The half-widths $h_j$ can be taken so that $h_j/U(t_j)\to\infty$. On the forward side there is also a universal lower bound $cU(t_j)/[E(t_j)^2(E(t_j)-E_\infty)^2]$ on the permissible duration, for a constant depending only on the cutoff.

The time parameter $\tau$ above is strictly increasing and tends to infinity. For the critical $H^{1/4}$ threshold on this same trajectory the entire high-frequency family satisfies
$$
\boxed{\displaystyle
\lim_{W\to\infty}\int_0^\infty
  \sup_{V\ge W,\,\sigma=\pm1}|\partial_\tau S_V^\sigma|^2\,d\tau=0 .}
\tag{1}
$$
More precisely, for all $0\le s<t$ and all $W,\sigma$,
$$
 |S_W^\sigma(t)-S_W^\sigma(s)|^2
 \le C\,[E(s)-E(t)]\,[\tau(t)-\tau(s)].                           \tag{2}
$$
Only the fixed cutoff enters $C$.

If $L(t)=O((1+t)^{1/4})$ fails, then at arbitrarily late increasing records $t_j$ of $U$ there are cutoffs $W_j\to\infty$ and two-sided time intervals $[\tau(t_j)-b_j,\tau(t_j)+b_j]$, $b_j\to\infty$, throughout which
$$
 \min_{\sigma=\pm1} S_{W_j}^{\sigma}\ge 3/4096 .                    \tag{3}
$$
The forward interval may independently be taken to have length $c/[E(t_j)-E_\infty]$ in $\tau$, with $c>0$ depending only on the cutoff and $E_\infty=\lim E$. Thus finite physical dissipation controls the time derivatives even at the critical exponent. The general length question remains open. These are written proofs.

## The physical variation in fractional arclength

At each time choose the angular origin so that the physical tangential speed $v$ has mean zero. Then $v_u=L'-KF$, where $K=Lk$, and
$$
 T_t=L^{-1}(-F_u N+vT_u),\qquad T_u=KN,\qquad N_u=-KT .
$$
Angular translations preserve the spectral quantities. Let $A$ be any smooth finite-band Fourier multiplier with real symbol. The two-dimensional scalar product below is $a\cdot b=\operatorname{Re}(\bar a b)$. Write $S_A=\int_0^1 T\cdot AT\,du$. The function $(AT)\cdot T_u$ has zero mean by Parseval. Let $b$ be its periodic primitive with zero mean and set $C_A=b-T\cdot AT$. In particular $(C_A)_u=-T\cdot(AT)_u$ and $\int C_A=-S_A$. Self-adjointness, periodic integration by parts and the formula for $v_u$ give the exact identity
$$
        S_A'=\frac2L\int_0^1 F\left[N\cdot(AT)_u+K C_A\right]du .    \tag{4}
$$
In detail, the normal term first contributes $N\cdot(AT)_u-KT\cdot AT$. The tangential term contributes $Kb$, since $\int v b_u=-\int v_u b=\int KFb$.

The Lean theorem `tangent_variation_integral` verifies this integration by parts on a closed Frenet curve for any smooth periodic test satisfying the displayed primitive and tangential-speed equations. The differentiation of the Fourier multiplier energy and the harmonic estimates below are analytic arguments. [Frenet and kernel identities](../../../LengthGrowth/ActualFlow/TangentKernelCut.lean) · [Cumulative verification](TimeActionVerification.json)

## Cancellation across the ends of an interval

Consider a dyadic multiplier $A_N$ with symbol $m(\omega_n/N)$, for a smooth real symbol supported on $1/2\le|\xi|\le2$. Constants below are uniform for a family bounded in each of the finitely many symbol derivatives used for integration by parts. Its periodic kernel $J_N$ satisfies $J_N(-z)=\overline{J_N(z)}$. If $d(z)$ is distance from zero on the unit circle, then
$$
 \int d(z)^j |J_N(z)|\,dz\le C N^{-j}\quad (j=0,1),\qquad
 \int d(z)^j |J'_N(z)|\,dz\le C N^{1-j}\quad(j=1,2).                \tag{5}
$$
Indeed $J_N$ is the periodization of $N\check m(Nz)$ in the angular-frequency convention (with the fixed Fourier normalization). The inverse transforms of $m$ and $i\xi m$ decay at least as fast as $(1+|x|)^{-5}$ by integration by parts. Periodizing their absolute moment bounds proves (5) and also gives $\int d^2|J_N|\le C N^{-2}$, $\int d^3|J_N'|\le C N^{-2}$.

Put $P=\|T_u\|_\infty=LM$. The zero mean of $J_N$ and $|T|=1$ imply $\|A_NT\|_\infty\le C\min(1,P/N)$. To bound the primitive in (4), fix any connected circular interval $I$. The real part of the integrand in
$$
 \int_{I\times I}\overline{T(x)}\,J'_N(x-y)T(y)\,dx\,dy
$$
is antisymmetric under $x\leftrightarrow y$. Thus only $I\times I^c$ contributes to $\int_I T\cdot (A_NT)_u$. The same cross integral has real part zero for $T\equiv1$, so one can replace $\overline{T(x)}T(y)$ there by $\overline{T(x)}T(y)-1$. Its magnitude is at most $\min(2,Pd(x-y))$. For displacement $z$ the measure of $\{x\in I:x-z\notin I\}$ is at most $2d(z)$, by covering the set by the endpoint intervals. Hence (5) gives
$$
 \left|\int_I T\cdot (A_NT)_u\right|\le C\min(1,P/N).
$$
The mean of $C_{A_N}$ is $-S_{A_N}$ and its oscillation is bounded by this interval estimate. Therefore
$$
                     \|C_{A_N}\|_\infty\le C\min(1,P/N).              \tag{6}
$$
The proof uses the Hermitian symmetry of the kernel and works for a single sign of Fourier frequency.

If the symbol is even, $J_N$ is real. Everywhere that the primitive estimate or the mean uses $\operatorname{Re}(\overline{T(x)}T(y)-1)$, this is exactly $-|T(x)-T(y)|^2/2$. Applying the two additional moment bounds gives
$$
             \|C_{A_N}\|_\infty\le C\min(1,P^2/N^2)
             \qquad\hbox{for a real even symbol}.                    \tag{6a}
$$
For the mean, use the zero mean of $J_N$ to subtract one inside the double integral defining $S_{A_N}$.

Both estimates have a local version. Put $P_*(x)=\mathcal M(|T_u|)(x)$, using centered interval averages on the unit circle. A pair at displacement $z$ separated by a boundary point $e$ can be joined through $e$ inside the interval centered at $e$ of radius $d(z)$. Its tangent difference is at most $2d(z)P_*(e)$. The measure bound for pairs at each endpoint in the cross integral and the same moment estimates therefore give, for the two endpoints $x,y$,
$$
 |C_{A_N}(x)-C_{A_N}(y)|\le C[g_N(x)+g_N(y)],\quad
 g_N(x)=\min(1,(P_*(x)/N)^r).
$$
Here $r=1$ for a Hermitian kernel and $r=2$ for a real even one. In the double integral for its mean, the pair $x,x-z$ can instead be joined in the interval centered at $x$. This gives $|S_{A_N}|\le C\int g_N$ using the kernel moment without a derivative. Integrating the oscillation bound in $y$ now gives $|C_{A_N}(x)|\le C[g_N(x)+\int g_N]$.

## Uniform time action

For clarity use any $0<\alpha<1$ in place of the exponent $1/2$ in $S$. Decompose its symbol using a smooth dyadic partition. Each term is $N^\alpha$ times a multiplier of the preceding type. Its rescaled symbol derivatives are uniform in $W$ because derivatives of $\chi(N|\xi|/W)$ are supported where $N/W$ is bounded above and below. Frequencies below the first nonzero mode give no term. Linearity and (6) yield
$$
                 \|C_A\|_\infty\le C_\alpha\sum_N
                      N^\alpha\min(1,P/N)\le C_\alpha P^\alpha .
$$
Smoothness on each compact time slab permits summation of (4) and differentiation of the spectral series. Parseval and interpolation give
$$
 \|(AT)_u\|_2^2\le (\|T_u\|_2^2)^{1-\alpha}
                          (\|T_{uu}\|_2^2)^\alpha .
$$
Here $\|T_u\|_2^2=2U$ and $\|T_{uu}\|_2^2=L^3\int(k_s^2+k^4)ds$. Integration by parts gives $\int k_s^2=\frac12\int k^4-\int kF$. Consequently
$$
 \frac{\|T_{uu}\|_2^2}{\|T_u\|_2^2}
       \le C L^2\big(M^2+\sqrt{D/E}\big).
$$
Applying Cauchy–Schwarz in (4) with $\int_0^1 F^2du=D/L$ gives, uniformly in both the sign and the cutoff,
$$
 |S_A'|^2\le C_\alpha D\,\omega_\alpha(t),\qquad
 \omega_\alpha=\frac E{L^2}\big[L(M+(D/E)^{1/4})\big]^{2\alpha}.      \tag{7}
$$
The local primitive bound gives a smaller clock. After dyadic summation it bounds $|C_A(x)|$ by $C_\alpha[P_*(x)^\alpha+\int P_*^\alpha]$. Hölder with $p=2+2\alpha$ then gives
$$
 \|K C_A\|_2^2\le C_\alpha\|K\|_p^{2+2\alpha}
 \le C_\alpha\left(\int_0^1 K^2du\right)^{1-\alpha}
                   \left(\int_0^1 K^4du\right)^\alpha .
$$
Indeed $|K|=|T_u|$ and the centered interval maximal operator is bounded on $L^p$, $p>1$. For this last fact, covering a maximal-average level set by intervals of average exceeding $\lambda$ and selecting disjoint intervals with triple dilates covering the set gives the weak $(1,1)$ inequality. Apply it to $|K|\mathbf 1_{|K|>\lambda/2}$ at level $\lambda/2$ and integrate in $p\lambda^{p-1}d\lambda$. The same argument applies on the circle, with the whole-circle average included.

Since $\int K^4du=L^3\int k^4ds$, (4) and the Fourier interpolation bound prove
$$
 |S_A'|^2\le C_\alpha D\,L^{2\alpha-2}E^{1-\alpha}J^\alpha.        \tag{7a}
$$
At $\alpha=1/2$ this is exactly $C D\tau'$. It is a positive continuous clock. The inequalities $J\ge4E^2/L$ and $EL\ge2\pi^2$ give $\tau'\ge c E/L^2$. If $\int_0^\infty E/L^2$ were finite, $|L'|/L\le\sqrt{2D E/L^2}$ and $\int D<\infty$ would bound $L$. The dilation identity $|\int FX\cdot N\,ds|=E$, with the origin on the current curve, gives $D\ge E^2/L^3$. Together with $EL\ge2\pi^2$, bounded $L$ would therefore force $\int D=\infty$. This proves $\tau(\infty)=\infty$. Integrating (7a) by Cauchy–Schwarz gives (2).

On each fixed smooth slice $S_V'$ tends to zero uniformly over both signs and all $V\ge W$ as $W\to\infty$. For example, write $S'_V=2\operatorname{Re}\sum a_V(n)\bar c_n\dot c_n$ and use the rapid decay of both coefficient sequences and $|a_V(n)|\le |\omega_n|^{1/2}\mathbf1_{|\omega_n|>W}$. The supremum is measurable by continuity in $V$ and density of rational cutoffs. Formula (7a) bounds its square divided by $\tau'$ by $C D$ in physical time. Dominated convergence proves (1), with the change of variables $d\tau=\tau' dt$.

## The full half-order energy in ordinary time

For $\alpha=1$, the even symbol $|\omega|\chi(|\omega|/W)$ satisfies $\|C_A\|_\infty\le CP$ by (6a), since $\sum_{N}N\min(1,P^2/N^2)\le CP$. To handle the odd symbol, write
$$
 \omega\chi(|\omega|/W)=\omega-Wm(\omega/W),\qquad
 m(\xi)=\xi[1-\chi(|\xi|)] .
$$
The symbol $m$ is smooth and compactly supported with $m(0)=0$. Formula (6), whose proof only needs these properties for a single scale, gives $CW\min(1,P/W)\le CP$ for the second term. Its local form gives $C[P_*(x)+\int P_*]$. The first term is $A=-i\partial_u$. It has $AT=KT$, $b=0$ and $C_A=-K$. Adding the even and signed odd symbols and dividing by two gives both primitive estimates for each one-sided tail. The bound $\|(AT)_u\|_2\le\|T_{uu}\|_2$ now establishes (7) and (7a) also at $\alpha=1$. In particular
$$
           |\partial_t H_W^\sigma|^2\le C D J .                       \tag{7b}
$$
For the unsigned half-order energies $H_{[N]}$ from a smooth even dyadic partition, even the sum of absolute band transfers satisfies $\sum_N|\partial_t H_{[N]}|\le C\sqrt{DJ}$. To see this, multiply each symbol in any finite subsum by the sign of its energy derivative at the time under consideration. The pointwise primitive estimates used absolute dyadic sums and hence remain uniform. The estimate of $\|(AT)_u\|_2$ is uniform by bounded overlap of the dyadic supports. Taking increasing finite subsums proves the assertion. Smooth Fourier decay on compact time intervals and dominated convergence applied as in (A) consequently give
$$
   \lim_{W\to\infty}\int_0^\infty
        \left(\sum_{N\ge W}|\partial_t H_{[N]}|\right)^{3/2}dt=0 .
$$

The pointwise stress inequality $M^6\le 2^{24}ED$ converts the endpoint estimate to
$$
   |\partial_t H_W^\sigma|
       \le C[E^{2/3}D^{2/3}+E^{1/4}D^{3/4}].                          \tag{8}
$$
On each individual smooth global flow $D$ is bounded and tends to zero. Thus the $3/2$ power of the right side is bounded by $C_{X(0)}D$, an integrable function in physical time. Pointwise uniform decay of the derivatives as $W\to\infty$ follows from the same smooth Fourier argument used for (1). This proves (A). [Physical stress and dissipation estimates](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/9610acc46dadc958e93d0c74b2f8c73b63a140f2/OpenProblems/LengthGrowth/Research/ForcePersistence/ForceDissipationPersistence.md)

At a high record let $X_j=U(t_j)^{1/3}$ and $W_j=X_j/256$. The first signed moment above $2W_j$ is at least $X_j/64$ on either side, by the signed moment bound in the reference below and the estimate $\sum_{|\omega|\le2W_j}|\omega||c_n|^2\le2W_j$. This yields $H_{W_j}^\sigma(t_j)\ge X_j/64$. Over a physical interval of length $h$ the variation is at most $h^{1/3}B_1(W_j)^{2/3}$ by Hölder. Since the initial high tails tend to zero, the interval of half-width
$$
                     h_j=(X_j/256)^3/B_1(W_j)^2
$$
stays in positive time for large $j$, and both tails are at least $X_j/128$ throughout it. This gives $h_j/U(t_j)\to\infty$.

For the separate forward estimate put $E_j=E(t_j)$, $\varepsilon_j=E_j-E_\infty>0$. Integration of (8) gives on any forward interval of duration $h$
$$
 |\Delta H_W^\sigma|\le C[E_j^{2/3}\varepsilon_j^{2/3}h^{1/3}
                        +E_j^{1/4}\varepsilon_j^{3/4}h^{1/4}].
$$
For $h=c U(t_j)/(E_j^2\varepsilon_j^2)$ the two terms are bounded by $C c^{1/3}X_j$ and $C c^{1/4}U(t_j)^{1/4}$, using $\varepsilon_j\le E_j$. A sufficiently small universal $c$ gives the stated forward duration at all sufficiently high records.

## Persistence and the remaining mean estimate

If $U$ is unbounded, take positive-time first records $U(t_j)\to\infty$. The one-sided finite-band record inequality gives at least $a=3/2048$ of critical moment on each sign above $U(t_j)^{1/3}/128$, for all sufficiently large $j$. Thus $W_j=U(t_j)^{1/3}/256$ gives $S_{W_j}^\sigma(t_j)\ge a$. The record inequality and the equivalence of bounded $U$ with the fourth-root length bound are established in the length-growth project. [Critical one-sided compactness and record frequencies](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/9610acc46dadc958e93d0c74b2f8c73b63a140f2/OpenProblems/LengthGrowth/Research/TangentSpectrum/CriticalOneSidedCompactness.md)

Write $B(W)$ for the integral in (1). For any two clock times separated by $d$, each relevant tail changes by at most $\sqrt{dB(W)}$. At the initial time both tails tend to zero with $W$. Thus for large $j$, $B(W_j)>0$, and $\tau(t_j)\ge a^2/[4B(W_j)]$. Taking $b_j=a^2/[16B(W_j)]$ gives (3) on both sides and $b_j\to\infty$. Formula (2) also permits $0\le\tau-\tau(t_j)\le a^2/(4C[E(t_j)-E_\infty])$ on the forward side.

Equivalently, the general length bound for a given flow holds if and only if there is some $W$ such that the subset of $\tau\ge0$ where both signed tails are at least $a/2$ has finite measure. If $U$ is bounded, $\sum_{|\omega|>W}|\omega|^{1/2}|c_n|^2\le 2\sup U/W^{3/2}$ makes this set empty for large $W$. If the length bound fails, monotonicity of the cutoff in $W$ and the intervals in (3) give the set infinite measure for every $W$. A uniform bound strictly below $a/2$ for the mean of either signed tail on all sufficiently late unit clock intervals, at some fixed cutoff, is likewise sufficient. The sign may be chosen separately on each interval.

Finite time action alone does not bound these means on an infinite clock. For example, choose a smooth increasing $g$ with $g=0$ on $(-\infty,0]$ and $g=1$ on $[1,\infty)$. The scalar tails $p_j(\tau)=g((\tau-4^j)/2^j)$ decrease in $j$ for $\tau\ge0$. Their derivative supports are disjoint, and $\int_0^\infty\sup_{j\ge J}|p_j'|^2d\tau=2^{1-J}\int_0^1|g'|^2\to0$. Every fixed $p_j$ nevertheless eventually equals one. This example identifies the missing control of the mean and makes no geometric assertion.
