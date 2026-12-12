# Critical dissipation on regions of low averaged bending

This analytic argument gives a necessary and sufficient condition for the fourth-root length bound. It does not establish the condition for every trajectory. Use the notation and hypotheses of [Bending decay by averaging](BendingDecayByAveraging.md). Fix any admissible averaging kernel and cutoff, and any constant $\Lambda>0$. On one smooth global closed planar free elastic flow define
$$
 \begin{aligned}
 Q_*&=\sup_{t\ge0,\ r>0}r\,[E(t)-J_r(t)],\\
 W_\Lambda&=\sup_{r>0}r\int_0^\infty
          \int_{\{x:\,A_r(t,x)\le\Lambda\}} F(t,x)^2\,ds\,dt .
 \end{aligned}
$$
Here $A_r=r^2\rho_r*e$, $e=k^2/2$, and $ds$ is arclength at the indicated time. The following conditions are equivalent.

1. $L(t)=O((1+t)^{1/4})$.
2. $E(t)=O((1+t)^{-1/4})$.
3. $\sup_t E(t)L(t)<\infty$.
4. $Q_*<\infty$.
5. $W_\Lambda<\infty$.
6. For some $c>0$, $\|k(t)\|_\infty\ge c E(t)$ at all times.

The key implication is from 5 to 6. The compensation in the proof uses only a small positive power, even though the conclusion is at the critical power one.

## The elementary implications

First $D=\int F^2\,ds=-E'$ and the stress identity $E=\int(W-W(0))\cdot T\,ds$ give
$$
               D\ge E^2/L^3,\qquad |L'|\le\sqrt{2ED}.
$$
Under condition 1, integration of $(1/E)'\ge L^{-3}$ gives 2. Under 2 the secant
$$
 |L(u)-L(v)|^2\le (u-v)[E(v)^2-E(u)^2]\qquad (u\ge v)
$$
gives 1 by summation over dyadic intervals, including a last partial interval. Together 1 and 2 imply 3.

For $r\ge L$, the kernel lower bound and full periods in an interval of radius $r$ give
$$
             A_r(x)\ge c r^2 E/L\ge c'(r/L)^2 .
$$
Here $EL\ge2\pi^2$ by total absolute curvature. Thus for $r\ge C L$ one has $J_r=E$, and at smaller scales $r(E-J_r)\le C LE$. Hence 3 implies 4. Also $A_r\le\Lambda$ anywhere forces $L\ge c_\Lambda r$. Under 1 this requires $t\ge c_X r^4$ for sufficiently large $r$, with constants also depending on $\Lambda$. By 2, the remaining loss after that time is $O(1/r)$, whereas at bounded radii the total energy loss suffices. Thus 1 implies 5.

Put $H=\max_x e(x)>0$. At $r=\sqrt{a_-/H}$, where $a_-$ is the lower cutoff in Section 1 of the averaging proof, $J_s=0$ for every $0<s\le r$. Hence 4 implies 6.

For 6 implying 2 use $H^3\le CED$. Here are details of the latter estimate. At a maximizer of $e$ the stress has magnitude $H$. On the interval of length $\ell=\min(L,H^2/(64D))$ starting there it differs from its initial vector by at most $H/8$. This gives $\int_I e\,ds\ge c H\ell$. Indeed if $\ell\sqrt H\le1$ use $|k_s|\le9H/8$ and the initial $|k|=\sqrt{2H}$. Otherwise use full subintervals of length $1/\sqrt H$ covering at least half of $I$, each with average bending at least $cH$ by the large-stress argument in Section 3 of the averaging proof. If $\ell=H^2/(64D)$ the estimate follows. If $\ell=L$, use $ED\ge E^3/L^3\ge c H^3$. Now condition 6 gives $D\ge c E^5$, proving 2 by integration.

## Truncated power dissipation

We prove a local-in-scale bound on $H_s^{\rm low}=E-J_s$, using $s$ as a length scale only in subscripts and scale integrals below. To avoid ambiguity put $B_s=H_s^{\rm low}$. Write $v(u)=(1+|u|)^{-20}$, and define the positive spatial radius $a(x)$ by
$$
 V_{a(x)}(x)=1,\qquad V_s(x)=s\int_{\mathbb R}v((x-y)/s)e(y)\,dy .
$$
This radius is unique since $V_s$ increases continuously from zero to infinity with $V_{\lambda s}\ge\lambda V_s$ for $\lambda\ge1$. We have $A_s\asymp V_s$ and
$$
 \begin{aligned}
 A_s(x)&\le C s/a(x)\quad (s\le a(x)),&
 A_s(x)&\ge c s/a(x)\quad (s\ge a(x)),\\
 \max(1,s/a(y))&\le C(1+A_s(x))(1+|x-y|/s)^{20}.                    \tag{1}
 \end{aligned}
$$
For the last inequality use $V_s(y)\le(1+|x-y|/s)^{20}V_s(x)$ and $V_s(y)\ge s/a(y)$ if $s\ge a(y)$.

Let $0<\beta\le1/400$, to be fixed below. At a fixed outer scale $r>0$, put
$$
 w_r(x)=\min(1,(a(x)/r)^\beta),\quad
 D_r^w=\int w_r F^2\,ds,\quad G=M(w_r^{1/2}|F|),\quad
 Z_r=\beta\int_0^r (s/r)^\beta B_s\,\frac{ds}{s}.
$$
The centered maximal operator $M$ on the periodic lift gives $\int G^2\,ds\le C D_r^w$. Here and below integrals of spatial densities are over one period, with scale integrals denoted by explicitly bounded limits and the logarithmic differential. For $0<s\le r$, (1) gives
$$
 d_s^\#(x)\le C(r/s)^{\beta/2}(1+A_s(x))^{\beta/2} G(x),              \tag{2}
$$
since $w_r(y)^{-1/2}\le(r/s)^{\beta/2}\max(1,s/a(y))^{\beta/2}$ and the factor $(1+\ell/s)^{10\beta}$ is absorbed by the denominator $1+\ell/s$ in $d_s^\#$.

Write $\delta=1/100,\ m(u)=\min(u,1/u),\ P_s=f_a(A_s,\rho_s*T)$, and $\bar P_s=\rho_s*P_s$. From Sections 5–6 of the averaging proof,
$$
 B_s'=-\int (1-\bar P_s)F^2\,ds-\int R_sF\,ds,\quad
 |R_s|\le C m(A_s)^\delta d_s^\#,\quad
 (\bar P_s-1)_+\le C m(A_s)^\delta.                                  \tag{3}
$$
There is a fixed $c_0>0$ such that $|\bar P_s(x)|\le1/2$ for $s\le c_0a(x)$. Indeed choose a fixed multiple of the kernel radius leaving a tail of mass less than $1/(2+2\|f_a\|_\infty)$. By (1) and kernel comparability $P_s=0$ in that neighborhood if $c_0$ is sufficiently small. Also
$$
        |1-\bar P_s(x)|\le C(1+A_s(x))^{-19/20}.                       \tag{4}
$$
For large $A_s$ use $P_s=1$ throughout the neighborhood of radius $c s A_s(x)^{1/20}$, by the two-sided bound for the kernel.

There is a fixed sufficiently small $\beta>0$ such that for every $r$,
$$
                           Z_r'\le-\tfrac14 D_r^w.                     \tag{5}
$$
In fact the coefficient of $F^2$ in the first term of $-Z_r'$ is bounded below by
$$
         \tfrac12\min(1,(c_0 a/r)^\beta)-C\beta w_r
           \ \ge\ (\tfrac12 c_0^\beta-C\beta)w_r .
$$
The error follows by integrating the last estimate in (3), using $m(A_s)\le C\min(s/a,a/s)$ and splitting at $a=a(x)$ when $a<r$. For the second term combine (2) and (3) to get
$$
 \int_0^r(s/r)^\beta |R_s(x)|\,\frac{ds}{s}
 \le C G(x)\int_0^r (s/r)^{\beta/2}m(A_s)^\delta(1+A_s)^{\beta/2}
           \,\frac{ds}{s}\le C G(x)w_r(x)^{1/2}.
$$
For $s\le a$ use $C(s/a)^\delta$ on the factors involving $A_s$, and for $s\ge a$ use $C(s/a)^{-\delta+\beta/2}$. The constants are uniform since $\beta\le\delta/4$. Cauchy–Schwarz gives a cost at most $C\beta D_r^w$ in $Z_r'$, proving (5). Differentiation is justified on compact time intervals since all sufficiently small scales have $B_s=E$ uniformly there.

## A compensated low-energy quantity

Set $K_r=B_r-Z_r/2$. We claim that some fixed $A_*>1$ and $C$ satisfy
$$
                    K_r'\ge-C\int_{\{A_r\le A_*\}} F^2\,ds.             \tag{6}
$$
By (1), $w_r^{-1}\le C(1+A_r)^\beta$. On $\{A_r>A_*\}$, (4) bounds the absolute cost of the $F^2$ term in $B_r'$ by $C A_*^{-19/20+\beta} D_r^w$. The error term on this same region, by (2) at $s=r$ and (3), is bounded by
$$
 C\int_{\{A_r>A_*\}} A_r^{-\delta+\beta/2}G|F|\,ds
       \le C A_*^{-\delta+\beta}D_r^w.
$$
Choose $A_*$ so large that these two costs sum to at most $D_r^w/32$. On the complementary region $|1-\bar P_r|\le C$ and $|R_r|\le C_{A_*}G$. Cauchy–Schwarz and Young's inequality bound both costs there by $D_r^w/32+C_{A_*}\int_{\{A_r\le A_*\}}F^2\,ds$. The positive contribution $-Z_r'/2\ge D_r^w/8$ proves (6).

Because $0\le B_s\le E$ and $E(t)\to0$ by the averaging proof, $K_r(t)\to0$ at every fixed $r$. Hence
$$
 K_r(t)\le C\int_t^\infty\int_{\{A_r\le A_*\}} F^2\,ds\,du
        \le C_\Lambda W_\Lambda/r .
$$
For the last inequality choose a fixed $0<\theta\le1$ so small that $A_{\theta r}\le C\theta A_r\le\Lambda$ whenever $A_r\le A_*$, by comparison with $V_r$. Condition 5 supplies the bound at scale $\theta r$.

Finally take $r=\sqrt{a_-/H(t)}$ separately at each observation time. At that time $B_s=E$ for every $s\le r$, so $K_r(t)=E(t)/2$. It follows that
$$
                 E(t)\le C_\Lambda W_\Lambda\sqrt{H(t)} .
$$
This proves 6 and the claimed equivalence. The weak dissipation bound itself remains to be proved or disproved on an arbitrary single trajectory.
