# Exact phase coordinates and exclusion of concentrated energy loss

This is an analytic sequel to [A nonincreasing phase integral in a high-frequency limit](MacroscopicPhase.md), hereafter called the phase limit. Under the hypotheses of that proof we obtain a closed evolution in physical time and an exact energy identity. In particular, the limiting bending loss has no singular part at interior physical times. The resulting system has a fourth-root energy estimate.

We use $b>0$ for the mean $U^2/2$ on one period $P_0$ of $U''=-U^3/2$, $U(0)=\sqrt2$, $U'(0)=0$. All spatial derivatives of the limiting curve below are taken in a coordinate of period $\mathcal P$, specified in the proof.

## 1. Statement

Let a sequence of smooth closed planar free elastic flows be defined on the common physical time interval $[0,T_0]$ with $T_0>0$. Write $s$ for physical arclength, $k$ for signed curvature, $T,N$ for tangent and left normal, $E=\tfrac12\int k^2\,ds$ and $F=k_{ss}+k^3/2$. Suppose $K_j\to\infty$ and
$$
 c\le \frac{L_j}{K_j}\le C,\qquad
 c\le \frac{|(k^2/2)T+k_s N|}{K_j^2}\le C                             \tag{1}
$$
everywhere on the slab, for fixed $0<c<C$. Use the subsequence and translations in the phase limit, taking a further subsequence if needed. There are a positive period $\mathcal P$, a closed curve $\widehat X(a,t)$ of that period and a positive function $M(t)$ on $0<t<T_0$ with the following properties.

* The functions $E_j(t)/K_j^3$ converge to $M(t)$ uniformly on compact interior time intervals. The rescaled energy losses $K_j^{-3}\int F_j^2\,ds\,dt$ converge as measures there to $-M'(t)\,dt$, with $M$ locally absolutely continuous.
* On compact interior time intervals $\widehat X_t,\widehat X_{aa}$ are square integrable, and $\widehat X_a$ is continuous in time in $L^2$. Write
  $$
  \widehat X_a=r\xi,\qquad |\xi|=1 .
  $$
  The function $r$ is bounded above and away from zero. Almost everywhere,
  $$
  \boxed{\displaystyle
     \widehat X_t=-\frac{3b}{r^2}\left(\frac{\xi}{r}\right)_a,\qquad
     M(t)=\int_0^{\mathcal P}\frac{da}{r},\qquad
     -M'(t)=3b\int_0^{\mathcal P}
             \left(\frac{2r_a^2}{r^7}+\frac{|\xi_a|^2}{r^5}\right)da .}        \tag{2}
  $$
  The limiting curve is the uniform spatial limit in the phase limit, expressed in its transported phase coordinate. These are equations for the coarse curve. The [length recovery theorem](LengthRecovery.md) relates its length to the lengths of the original curves at every interior time.
* In particular,
  $$
   -M'\ \ge\ \frac{24b}{25}\frac{M^5}{\mathcal P^6},
   \qquad
   M(t)\le \left(\frac{25}{96b}\right)^{1/4}
                         \mathcal P^{3/2}t^{-1/4}.                        \tag{3}
  $$

No assertion about singular energy loss exactly at the initial or final time is needed. Condition (1) is restrictive. In particular this result does not control creation or destruction of waves at stress zeros and does not solve the unrestricted fourth-root length problem.

## 2. The winding number fixes the limiting phase

Use $\sigma=s/K_j$, $\epsilon=K_j^{-2}$, $u=k/K_j$, $p=k_s/K_j^2$, $f=F/K_j$, $e=u^2/2$, $S=(e^2+p^2)^{1/2}$ before passage to the limit. Write $d_j=\int f^2\,d\sigma$. The phase $\phi$ modulo $P_0$ given by $u=\sqrt S\,U(\phi)$, $p=S U'(\phi)$ has an integer winding $n_j$ over the spatial circle. It is independent of time since $S>0$. The identities $\epsilon u_\sigma=p$, $p_\sigma=f-ue/\epsilon$, $S_\sigma=pf/S$ give
$$
 \epsilon \phi_\sigma=\sqrt S-\frac{\epsilon U(\phi) f}{2S}.
$$
At $U'=0$ the formula follows from differentiating $p$, since $U^4=4$ there. Thus
$$
 \left|\int\sqrt S\,d\sigma-\epsilon n_j P_0\right|
      \le C_1\epsilon\sqrt{d_j}.                                         \tag{4}
$$
As $\int_0^{T_0} d_j\,dt$ is uniformly bounded, there are times with bounded $d_j$. By (1) we can arrange $b\epsilon n_j P_0\to\mathcal P$ with $0<\mathcal P<\infty$.

We recall the conclusions of the phase limit in its new clock $\tau\in[0,1]$ and spatial variable $y\in\mathbb R/\mathbb Z$. The original time converges uniformly as a function of this clock to $t(\tau)$, with $t(0)=0$, $t(1)=T_0$, $t'=\alpha\ge0$. The normalized bending converges uniformly in this clock to $m$, bounded above and away from zero. There is a constant $\Delta\ge T_0$ such that
$$
 m'=-d,\qquad d=\Delta-\alpha,\qquad
 q_y=\frac{\nu_\tau-d\,dy}{m},\qquad \nu_\tau\ge0,\qquad
 \nu_\tau(\mathbb R/\mathbb Z)=d.                                      \tag{5}
$$
Here $\nu_\tau\,d\tau$ is the limit of the normalized energy loss in the clock and $q$ is bounded in $L^\infty_\tau BV_y$. Write $Z=X_y$ for the derivative of the uniform limit of the rescaled curves $X_{\rm phys}/K_j$. It is bounded. Put $B=\{\tau:\alpha(\tau)>0\}$. We have
$$
 X_\tau=qZ+R,\qquad
 R=0\text{ on }B^c,\qquad
 Z=\frac{m\xi}{S},\quad W=S\xi,\quad g_*=\frac{m}{bS},
 \quad R=-\frac{3\alpha}{g_*}W_y\text{ on }B.                            \tag{6}
$$
In these limit formulas $c\le S\le C$ on $B$, $|\xi|=1$, and $\sqrt\alpha Z_y$ and $R/\sqrt\alpha$ belong to $L^2$ there.

Set $n=\sqrt{m|Z|}$. At almost every time in $B$ there is a subsequence with bounded $d_j$ at the corresponding times, by the stress recovery in the phase limit. Its endpoint phase formula and (4) give $\int n\,dy=\mathcal P$ there. The global nonincrease in the phase limit now gives
$$
                      \int n\,dy=\mathcal P
             \quad\text{for almost every }\tau\in I=\{0<t(\tau)<T_0\}.   \tag{7}
$$
Indeed every interior physical time has sets of positive measure in $B$ before and after it, by absolute continuity of $t$. The set $I$ is an open interval.

## 3. Local equality

On $I$ we have the distributional conservation law
$$
 n_\tau=(qn+J)_y,\qquad
 J=\frac{\sqrt S}{2}\xi\cdot R\ \text{on }B,\qquad
 J=0\ \text{on }B^c .                                                  \tag{8}
$$
Here are details localizing the phase limit, in particular where $\alpha=0$. Repeat Section 6 of that proof with a smooth nonnegative weight $\chi(y,\tau)$ compactly supported in time in $I$. Use
$$
 Y_h=\frac{X(y+h/2)-X(y-h/2)}h,\qquad
 \varphi=(|Y_h|^2+\kappa^2)^{1/4}
$$
with the Euclidean derivatives of $\varphi$ understood as evaluated at $Y_h$. First average over $\eta<h<h_0$ with probability measure $dh/(h\log(h_0/\eta))$, then send $\eta$ and finally $\kappa$ to zero. In the differentiated spatial integrals the derivatives falling on $\chi$ give, after these limits,
$$
                   \iint\big(\chi_\tau n-\chi_y(qn+J)\big)\,dy\,d\tau .
$$
In fact the two spatial terms before passage to the limit are
$-\sqrt m\,\chi_y\bar q\,\varphi$ and
$-\sqrt m\,\chi_y\,D\varphi\cdot(\rho_h*R)$, where the bar averages the two shifts by $\pm h/2$ and $\rho_h$ is the centered box kernel of width $h$. On $B$ use the lower bound on $|Z|$ after passing to the $h$ limit, and on $B^c$ the second term vanishes. The interior terms on $B$ have limit equal to the local density of (13) of the phase limit multiplied by $\chi$, which is nonpositive as a measure.

For clarity, on $B^c$ only the integral against the positive part $\gamma=\nu_\tau/m$ of the decomposition in (5) needs an estimate. Put
$$
 A_h=\int \chi\varphi\,d\bar\gamma,\qquad
 B_h=\int \chi\varphi(\rho_h*\gamma)\,dy.
$$
Since $\chi$ is independent of $h$, the same integration in $h$ bounds the transport contribution from $\gamma$ by $-2A_h+3B_h/2+h\partial_h B_h$ before averaging. In both $A_h$ and $B_h$, replacing $\chi(y,\tau)$ by $\chi(w,\tau)$ at the point $w$ integrated against $\gamma$ costs $O(h)\|\chi_y\|_\infty$ for $0<\kappa\le1$. With the latter weight, the triangle inequality for the two pieces of a chord crossing $w$ still gives the logarithmically averaged bound $[B_h]\le(4/3)[A_h]+O(\sqrt\kappa+1/\log(h_0/\eta))$. The constant part $-d\,dy/m$ in (5) combines with $m'$ to give zero in the limit as before. These arguments yield $n_\tau-(qn+J)_y\le0$ on $I$. By (7) this nonpositive distribution has zero spatial integral, hence vanishes. This proves (8).

## 4. Passage through possible intervals of stopped physical time

Take a continuous phase potential on the spatial lift satisfying
$$
 A_y=n,\qquad A_\tau=qn+J,\qquad A(y+1,\tau)=A(y,\tau)+\mathcal P.
$$
For example, take the zero-mean periodic primitive of $n-\mathcal P$, add $\mathcal P y$, and add a time primitive of the spatial mean of $qn+J$. Equation (8) gives the derivatives. The potential and $X$ are locally $H^1$ in time with values in spatial $L^2$, uniformly Lipschitz in space, and thus have jointly continuous representatives. The same follows for their lifts on compact intervals.

The nondecreasing map $y\mapsto A(y,\tau)$ need not yet be strictly increasing. Nevertheless
$$
                     \widetilde X(A(y,\tau),\tau)=X(y,\tau)              \tag{9}
$$
defines a continuous curve of period $\mathcal P$ in the first argument. Indeed $|Z|=n^2/m\le C_2 n$ gives
$|X(y_2,\tau)-X(y_1,\tau)|\le C_2(A(y_2,\tau)-A(y_1,\tau))$ for $y_1<y_2$, first almost everywhere in time and then everywhere by continuity. This gives constancy on collapsed intervals and a uniform spatial Lipschitz bound in the new variable $a=A(y,\tau)$. Joint continuity follows by lifting convergent $(a,\tau)$ sequences to bounded $y$ sequences and using (9).

In distributions, $\widetilde X_\tau$ is the pushforward by $(y,\tau)\mapsto(A(y,\tau),\tau)$ of
$$
                  n X_\tau-Z A_\tau=nR-ZJ.                            \tag{10}
$$
To verify this take a periodic smooth test $\psi(a,\tau)$ supported inside $I$ in time. The integral of $\widetilde X\,\psi_\tau$ pulls back to the integral of $X(n\,\partial_\tau(\psi(A,\tau))-A_\tau\partial_y(\psi(A,\tau)))$. Integrate by parts using $\partial_\tau n=\partial_y A_\tau$. This is legitimate by smoothing the two potentials $X,A$ in space-time, integrating for the smooth functions, and passing to the limit by local uniform and strong $H^1$ convergence. Products of first derivatives converge in $L^1$. The spatial periods are preserved by smoothing the periodic part of $A$.

The density in (10) vanishes on $B^c$ before pushforward. On $B$ the spatial change is uniformly bi-Lipschitz, with no change in the time variable. Thus the pushforward is absolutely continuous in space-time, with $\widetilde X_\tau=0$ on $B^c$. There (10) gives
$$
 \widetilde X_\tau=R-\frac12\xi(\xi\cdot R),\qquad
 \widetilde X_a=r\xi,\quad r=S^{-1/2},\quad
 \widetilde X_\tau=-\frac{3b\alpha}{r^2}\left(\frac{\xi}{r}\right)_a .  \tag{11}
$$
Indeed $n=mr$, $Z=mr^2\xi$, and $W_y/g_*=b W_a/r$ with $W=\xi/r^2$. All quantities on the right are expressed in the new spatial coordinate. We have
$$
 \int_{I\cap B}\int_0^{\mathcal P}
       \left(\frac{|\widetilde X_\tau|^2}{\alpha}
                    +\alpha|\widetilde X_{aa}|^2\right)da\,d\tau<\infty    \tag{12}
$$
by (6) and the uniform bi-Lipschitz bound there.

It follows that $\widetilde X(a,\tau)=\widehat X(a,t(\tau))$ with $\widehat X_t,\widehat X_{aa}$ square integrable in physical time. In detail, $t$ is nondecreasing and absolutely continuous. By (12) and the vanishing derivative on $B^c$, $\widetilde X$ is locally $H^1$ in $\tau$ with values in spatial $L^2$. Hence the constant intervals of $t$ are fibers of $\widetilde X$ by (10). Apart from their countably many image values, a physical time has a unique preimage, and the pushforward of $\alpha\,d\tau$ is Lebesgue measure $dt$. Thus $\widetilde X_\tau/\alpha$ on $B$ defines an $L^2(da\,dt)$ derivative of $\widehat X$, as follows by integrating between any two physical times and changing variables. The spatial assertion follows from (12) by the same change of variables. This proves the evolution equation in (2).

## 5. Energy identity and absence of interior concentration

On compact physical time intervals $V=\widehat X_a$ belongs to $L^2_t H^1_a$ with $V_t\in L^2_t H^{-1}_a$. It is continuous into spatial $L^2$. One direct proof is to take Fourier truncations of $V$ and bound the oscillation in time of the squared $L^2$ norm of a difference by twice the product of its $L^2_t H^1_a$ norm and the $L^2_t H^{-1}_a$ norm of its time derivative. Its mean squared norm also tends to zero. Thus the truncations converge uniformly in time in $L^2$. Since $C^{-1/2}\le|V|\le c^{-1/2}$ almost everywhere by (11)–(12), the same bounds hold almost everywhere in space at every interior physical time using this continuous representative.

Put $M(t)=\int_0^{\mathcal P}|V|^{-1}\,da$. This is locally absolutely continuous and satisfies
$$
 M'=\int_0^{\mathcal P}(\xi/r^2)_a\cdot\widehat X_t\,da .
$$
Indeed extend $|V|^{-1}$ smoothly to a function on the plane with bounded first and second derivatives agreeing on a neighborhood of the allowed annulus. Use the chain rule on spatial mollifications of $\widehat X$ and integrate by parts in $a$. Their first and second spatial derivatives and first time derivatives converge strongly in space-time $L^2$ on compact intervals, justifying the limit by boundedness of the extended derivatives and almost everywhere convergence along a subsequence. Substitution of (11) in physical time gives the energy identity in (2), since $\xi\cdot\xi_a=0$.

On $B$, the change of variable $da=mr\,dy$ gives $M(t(\tau))=m(\tau)$ almost everywhere. In fact this equality holds throughout $I$. On the support of $\alpha\,d\tau$ inside $I$ it follows by continuity. Every complementary open interval inside $I$ has endpoints in this support, since its physical time is strictly between $0$ and $T_0$. The physical time is constant on that interval, whereas $m'=-\Delta$ almost everywhere there. This contradicts equality at both endpoints, so there is no such interval. It follows also that $B^c\cap I$ has measure zero. Indeed $m=M\circ t$ implies $m'=\alpha M'(t(\tau))$ almost everywhere, with zero derivative on $\{\alpha=0\}$, by the substitution formula for nondecreasing absolutely continuous functions. On $B^c$ that contradicts $m'=-\Delta<0$.

We have proved strict increase of $t$ between interior times. Uniform convergence of the time changes therefore gives uniform convergence of the inverse clocks on compact interior physical time intervals. Since the rescaled energies converge uniformly to $m$ in the clocks, they converge to $M$ in physical time on those intervals. Differentiating in distributions and using monotonicity gives the asserted weak convergence of the energy loss measures.

In fact (10) of the phase limit is an equality almost everywhere in $I$, including equality as a spatial measure at almost every time. To see this, (13) of that proof integrates the nonnegative gap against a strictly positive weight. Its integral must vanish by (7), since $I\setminus B$ has measure zero. Thus $\nu_\tau$ is absolutely continuous in space as well. In the notation of that proof the conditional force $F_*$ is the exact orthogonal projection
$$
 F_*=\frac{3}{2g_*}\,S_y w
         +\frac{3S}{g_*}\,(\xi_y\cdot J_{\rm rot}\xi)\,x
     =-\widehat X_t\cdot N ,
$$
where $J_{\rm rot}$ denotes rotation by $\pi/2$, $x=e/S$, $w=p/S$ are the phase marks, and $N=w\xi+xJ_{\rm rot}\xi$. Indeed equality is required in both steps of (10) there, including the projection onto $w,x$. In particular, let $\chi\ge0$ be a continuous function compactly supported in the interior time interval $I$. For any continuous test $G$ of space, time and marks,
$$
 \int\chi |f_j-G|^2\,d\Lambda_j\longrightarrow
                    \int\chi|F_*-G|^2\,d\Lambda ,
$$
by expanding the square, using the two weak convergences from the phase limit and the equality of the projected square measure just proved. Approximate $F_*$ in $L^2(\chi\Lambda)$ by bounded continuous tests. It follows that $\int_{B_j}\chi f_j^2\,d\Lambda_j\to0$ whenever $\Lambda_j(B_j)\to0$. This excludes residual force concentration in the interior.

## 6. A fourth-root bound for the effective bending

At almost every time put $Y=r^{-5/2}\xi$. By closure $\int r^{7/2}Y\,da=0$. For every $a$ the vector $Y(a)$ is therefore a weighted average of differences $Y(a)-Y(z)$ with positive weights of unit mass, giving
$$
 \|Y\|_\infty\le\sqrt{\mathcal P}\,\|Y_a\|_2,\qquad
 \int |Y|^2\,da\le\mathcal P^2\int |Y_a|^2\,da .
$$
Since $|Y_a|^2=25 r_a^2/(4r^7)+|\xi_a|^2/r^5$, (2) and Hölder's inequality yield
$$
 -M'\ge \frac{24b}{25}\int |Y_a|^2\,da
       \ge\frac{24b}{25\mathcal P^2}\int r^{-5}\,da
       \ge\frac{24b}{25\mathcal P^6}\,M^5 .
$$
Integrating the inequality for $M^{-4}$ from a positive time and then sending that time to zero proves (3).

The constant in (3) involves the conserved phase period. The argument does not bound that period across general slabs where stress zeros may occur or where (1) fails. The formalization uses the same [limit and local loss distribution](../MacroscopicPhase/README.zh.md) throughout. See the [physical-time equation](../PhaseRealization/README.zh.md), [energy identities and estimates](../OptimalVelocity/README.zh.md) and [marked square-error limit](../MarkedSquare/README.zh.md). The exclusion of a singular part of the loss applies to interior physical times.
