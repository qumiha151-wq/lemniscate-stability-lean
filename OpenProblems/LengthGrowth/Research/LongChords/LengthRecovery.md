# The actual length at every interior time in the one-scale limit

Under the assumptions and along the subsequence of [Phase coordinates](PhaseCoordinates.md), the length of the original curves satisfies
$$
 \boxed{\displaystyle
 \frac{L_j(t)}{K_j}\ \longrightarrow\
   \ell(t)=\frac{1}{b}\int_0^{\mathcal P}r(a,t)\,da,\qquad
 \ell'(t)=3\int_0^{\mathcal P}\frac{|\xi_a|^2}{r^3}\,da .}              \tag{1}
$$
Convergence is uniform on compact subintervals of $0<t<T_0$. The limit is locally absolutely continuous and its derivative formula holds almost everywhere. In particular the limit is strictly increasing. Here $b$ is the mean of $U^2/2$ on the unit curvature oscillator, and $\widehat X_a=r\xi$, $|\xi|=1$ for the limiting curve in phase coordinates.

We also obtain strong recovery of the full stress vector $W_j$ in the bending coordinate, in spatial $L^2$ uniformly on compact interior time intervals.

The factor $1/b$ matters. Uniform convergence of the rescaled positions alone would only give lower semicontinuity of the length. The instantaneous force may also be large on a sequence of exceptional time slices. We use a spatial average whose radius increases as the square root of elapsed physical time. The error accumulated by this choice is controlled by the energy lost on the interval and by the ratio between the wave scale and the initial radius.

Throughout we assume both $L_j/K_j$ and the stress magnitude divided by $K_j^2$ stay between fixed positive constants on the entire common time interval. Thus (1) does not imply the general fourth-root length bound.

## 1. Estimates at finite frequency

Use the notation and exact bending coordinate $y$ of [Macroscopic phase](MacroscopicPhase.md), but use physical time $t$ throughout. Suppress the index $j$. In particular
$$
 \epsilon=K_j^{-2},\quad \sigma=s/K_j,\quad X=X_{\rm phys}/K_j,\quad
 u=k/K_j,\quad p=k_s/K_j^2,\quad e=u^2/2,\quad f=(k_{ss}+k^3/2)/K_j,
$$
$$
 W=eT+pN,\quad S=|W|,\quad m=\int(e+\epsilon^2)\,d\sigma,\quad
 g=\frac{d\sigma}{dy}=\frac{m}{e+\epsilon^2},\quad
 Z=X_y=gT,\quad d=\int g f^2\,dy .
$$
The period of $y$ is one. In this proof $m$ denotes the finite-frequency quantity. Constants denoted by $C$ below can change and depend only on the fixed bounds and the chosen smooth kernels. Equations (3)–(4) there give
$$
 \int_I g\,dy\le C(|I|+\epsilon),\qquad
 X_t=qZ+U_0+\epsilon\partial_y U_1,\qquad
 \int |q_y|\,dy\le C(d+\epsilon\sqrt d),\qquad
 |U_i|\le Cg|f| .                                                      \tag{2}
$$
Here $q=H_j/m$ and $|I|$ denotes the length of a spatial interval. We have $0<c_1\le m\le C$, $c\le S\le C$. The vector $V=mW/S^2$ satisfies
$$
 |V_y|\le Cg|f|,\qquad Z=V+\epsilon\partial_y B+R,\qquad
 |B|\le C,\qquad |R|\le Cg(\epsilon|f|+\epsilon^2).                     \tag{3}
$$
Indeed $W_y=gfN$, $T=eW/S^2-pJW/S^2$ and $gp=\epsilon u_y$, where $J$ denotes quarter rotation. Take $B=-uJW/S^2$ and use the product rule.

There is also a scalar estimate for the actual normalized length $l=L_j/K_j$,
$$
             \left|b l-\int |V|\,dy\right|
                            \le C(\epsilon\sqrt d+\epsilon^2).           \tag{4}
$$
To see this, $\int |V|\,dy=\int (e+\epsilon^2)/S\,d\sigma$. In the fast phase of Section 2 of [Phase coordinates](PhaseCoordinates.md), $e/S=U(\phi)^2/2$ and $\epsilon\phi_\sigma=\sqrt S-\epsilon U(\phi) f/(2S)$. Differentiate $\epsilon R_0(\phi)/\sqrt S$ where $R_0'=U^2/2-b$ is periodic and $R_0$ is taken periodic. This derivative equals $e/S-b+O(\epsilon |f|)$, since $|S_\sigma|\le |f|$. Its integral vanishes, proving (4).

## 2. Averaging at a variable spatial radius

Fix a smooth nonnegative even kernel $\rho$ of integral one with support in $[-1,1]$. Let $\rho_h(y)=h^{-1}\rho(y/h)$, with periodic summation, and $Z_h=\rho_h*Z$. We only use $\epsilon\le h<1/8$. For any kernel of fixed bounded shape at this scale, convolution of $g$ is uniformly bounded by (2). Also
$$
 \left\|\frac1h\int_{|z-y|\le h}g(z)|f(z)|\,dz\right\|_{L^2_y}
       \le C\sqrt d .                                                 \tag{5}
$$
Square by Cauchy–Schwarz using the local bound for $g$, then integrate in $y$. Applying (3) gives
$$
 \|Z_h\|_\infty\le C,\qquad
 \|\partial_y Z_h\|_2\le C(\sqrt d+\epsilon/h^2),\qquad
 \|Z_h-V\|_2\le C(h\sqrt d+\epsilon/h).                                \tag{6}
$$
For the second estimate, smooth $V_y$, transfer two kernel derivatives to the bounded $B$ term, and use (5) with one kernel derivative for $R$. For the third estimate, the difference between the smoothing of $V$ and $V$ is bounded pointwise by the integral of $|V_y|$ over a radius $h$. These arguments hold for derivatives of a smoothing with any fixed smooth compactly supported kernel of this scale, with no need for positivity or unit mass for the second estimate.

Choose a smooth function $\Psi$ on the plane with bounded first and second derivatives. We will use functions equal to $|z|$ or $|z|^2$ on the fixed annulus containing the range of $V$. Put
$$
                       J_h(t)=\int\Psi(Z_h)\,dy.
$$
For fixed $h$ we claim
$$
 \big|\partial_t J_h\big|\le C(d+\epsilon^2/h^4),\qquad
 \big|\partial_h J_h\big|\le Ch(d+\epsilon^2/h^4).                      \tag{7}
$$

For the first claim use $\partial_t Z_h=\partial_y(\rho_h*X_t)$ and integrate by parts. The contribution of $U_0+\epsilon\partial_y U_1$ is bounded by $C\|\partial_y Z_h\|_2\sqrt d$ using (5) and $\epsilon/h\le1$. Write the transport part as
$$
 \rho_h*(qZ)=qZ_h+C_h,\qquad
 C_h(y)=\int\rho_h(y-z)(q(z)-q(y))Z(z)\,dz.
$$
The $qZ_h$ contribution before integration by parts is
$\int q_y(D\Psi(Z_h)\cdot Z_h-\Psi(Z_h))\,dy$, bounded by $C\int |q_y|$. The commutator satisfies $|C_h(y)|\le C\int_{|z-y|\le h}|q_y(z)|\,dz$ by (2). Hence $\|C_h\|_1\le Ch\int |q_y|$. The elementary estimate $\|\partial_y Z_h\|_\infty\le C/h$ now suffices after integration by parts. Use $\epsilon\sqrt d\le(d+\epsilon^2)/2$. This proves the first bound.

For the second bound use the evenness of $\rho$. The function $\Theta(z)=-\rho(z)-z\rho'(z)$ has zero integral and zero first moment. It has a smooth compactly supported second primitive $\kappa$ by integration from the left. Thus $\partial_h\rho_h=h\,\partial_{yy}\kappa_h$. Integration by parts bounds $|\partial_h J_h|$ by
$Ch\|\partial_y Z_h\|_2\|\partial_y(\kappa_h*Z)\|_2$, as claimed.

## 3. Uniform recovery in physical time

On any compact interior time interval the integrated losses have no concentration, by [the energy identity](PhaseCoordinates.md). In particular, slightly enlarging the interval within $(0,T_0)$,
$$
          \lim_{\lambda\downarrow0}\limsup_{j\to\infty}
          \sup_{|I|\le\lambda}\int_I d_j(t)\,dt=0.                     \tag{8}
$$
This also follows at once from uniform convergence of the decreasing normalized energies to the continuous $M$.

We first show that $\epsilon^2 d_j(t)\to0$ uniformly on compact interior intervals. The exact [force differential inequality (5)](../ForcePersistence/ForceDissipationPersistence.md) is
$$
 D'\le(36\|k\|_\infty^4+8\|k_s\|_\infty^2)D,\qquad D=\int F^2\,ds .
$$
Since $D=K_j^3 d_j$ and the stress is bounded by $C K_j^2$, we have $\epsilon^2 d_j'\le C_0 d_j$ for a fixed $C_0>0$. For an interior $t$ put $s=t-\epsilon^2/C_0$. The function
$$
 (x-s)d_j(x)+2E_j(x)/K_j^3
$$
is nonincreasing on $[s,t]$ by the differential inequality and the energy law. Consequently
$$
        \epsilon^2 d_j(t)\le 2 C_0\int_s^t d_j(x)\,dx=o(1)
$$
uniformly there by (8).

Let $t_j\to t_*$ be any sequence in the original compact interior interval. Fix $B_0\ge1$ and use $h(t)=\sqrt{B_0^2\epsilon^2+t-t_j}$. At the initial time, (6) and the preceding estimate yield
$$
 \left|\int\Psi(V_j(y,t_j))\,dy-J_{h(t_j)}(t_j)\right|\le C/B_0+o(1).
$$
Take $0<H<1/8$ small enough that $t_*+H^2$ is still in the enlarged interior interval. Compare with the time $s_j=t_j+H^2-B_0^2\epsilon^2$, which for large $j$ is later than $t_j$. Since $h h'=1/2$, (7) gives
$$
  |J_{h(t_j)}(t_j)-J_H(s_j)|
   \le C\int_{t_j}^{t_j+H^2}d_j(t)\,dt + C/B_0^2.                      \tag{9}
$$
The last term follows by integrating $\epsilon^2/h^4$. [Lean time estimates](../../LengthGrowth/ActualFlow/MovingAverage.lean) · [Audit](LengthRecoveryVerification.json). The original audit covers the time estimates. The [complete Lean proof of the conclusions](../ActualRecovery/README.zh.md) uses a square-norm argument for the spatial estimates, passes to the limit and returns to the original length and stress.

For fixed $H$ the rescaled positions in the bending coordinate converge uniformly on compact interior intervals in physical time. This follows from the uniform convergence in the common clock and uniform convergence of the inverse clocks proved in [Phase coordinates](PhaseCoordinates.md). Thus $J_H(s_j)$ converges to $\int\Psi(\rho_H*X_y(\cdot,t_*+H^2))\,dy$, now using the limiting bending coordinate.

Here $X_y$ is continuous into spatial $L^2$ in physical time. To check this point, the limiting relations give $X_y=M|\widehat X_a|\widehat X_a$ evaluated at $a=A(y,t)$ for almost every time. The lift $A$ is jointly continuous on interior intervals, and the spatial maps are uniformly bi-Lipschitz there, first at almost every time by $A_y=Mr$ and then at every time by continuity. The right side of the formula for $X_y$ is continuous into $L^2$ since $\widehat X_a$ is continuous into $L^2$ and bounded, and composition with $A$ is uniformly bounded on $L^2$ and strongly continuous on each fixed function by continuous approximation. The formula therefore extends to every interior time by the distributional derivative of the continuous positions. The same reasoning applies to $A_y=Mr(A,t)$. In particular $|X_y|$ stays in the annulus used for $\Psi$, enlarged by a fixed margin if needed.

Sending $H\downarrow0$ and $B_0\to\infty$ in (9), using (8), gives
$$
     \int\Psi(V_j(y,t_j))\,dy\ \longrightarrow\
       \int\Psi(X_y(y,t_*))\,dy .
$$
With $\Psi$ equal to the norm on the annulus, equation (4) and $\epsilon\sqrt{d_j(t_j)}\to0$ give $b l_j(t_j)\to\int |X_y(y,t_*)|\,dy=\int r(a,t_*)\,da$. This proves uniform convergence by the sequential criterion.

With $\Psi$ equal to the squared norm on the annulus, the result gives convergence of the squared $L^2$ norms. By (3), $V_j(\cdot,t_j)$ converges weakly in $L^2$ to $X_y(\cdot,t_*)$ since the error tends to zero on smooth spatial tests, $X_j$ converges uniformly, and $V_j$ is uniformly bounded. Together these give strong convergence. Inversion on the fixed annulus is Lipschitz, so $W_j=m_j V_j/|V_j|^2$ tends strongly to $M X_y/|X_y|^2$ at the limiting time. Again the convergence is uniform on compact interior intervals by continuity and the sequential criterion.

Finally apply the same chain rule as in Section 5 of [Phase coordinates](PhaseCoordinates.md) to the norm of $\widehat X_a$, smoothly extended away from its range. The derivative of its integral is
$$
 -\int \xi_a\cdot\widehat X_t\,da
    =3b\int \xi_a\cdot(\xi/r)_a\,r^{-2}\,da
    =3b\int |\xi_a|^2 r^{-3}\,da.
$$
It is strictly positive almost everywhere, since a spatially constant direction is incompatible with $\int r\xi\,da=0$. This proves (1). All conclusions concern this specific limit regime. This recovery theorem uses a positive lower stress bound. [The result allowing zeros](PhaseThroughZeros.md) concerns phase monotonicity under a weighted loss hypothesis. See [the global examples](../../LengthGrowth/TwoEnds/AllTurnLimits.lean) for a different regime with logarithmic length growth.
