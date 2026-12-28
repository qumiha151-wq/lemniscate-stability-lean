# A common disk for every slice of a nondegenerate high-frequency slab

This is an analytic consequence of the [macroscopic phase limit](../../../LengthGrowth/Research/LongChords/MacroscopicPhase.md) and [exact phase coordinates](../../../LengthGrowth/Research/LongChords/PhaseCoordinates.md). The extra issues here are a rough scalar drift, the possibility of loss of the tangent direction in the initial trace, and concentrations of energy loss exactly at either endpoint. We give the arguments for all three. No bound on the instantaneous elastic force is assumed.

## 1. Statement

Fix $0<c<C$ and $T_0>0$. For a smooth closed planar free elastic flow on $[0,T_0]$, let $\Gamma(t)$ be the image, $H(t)$ its closed convex hull, $L$ its length, $k$ its curvature in arclength $s$, and $T,N$ its unit tangent and left normal. Suppose, for a constant $K$,

$$
 c\le L/K\le C,\qquad
 c\le |(k^2/2)T+k_sN|/K^2\le C                                      \tag{1}
$$

everywhere in space and time.

**Common disk theorem.** There are $K_0<\infty$ and $\rho>0$ depending only on $c,C,T_0$ such that for $K\ge K_0$,

$$
                 \bigcap_{0\le t\le T_0} H(t)
               \quad\text{contains a disk of radius }\rho K.           \tag{2}
$$

In particular no two slices can lie on opposite sides of a line, even with vanishingly small time difference or separation. In addition, for every $\delta>0$ there exist $K_\delta,\rho_\delta>0$ depending only on $c,C,T_0,\delta$ such that, for $K\ge K_\delta$,

$$
 H(t_1)+\overline B(0,\rho_\delta K)\subset H(t_2)
 \quad\text{if}\quad \delta\le t_1,\quad t_1+\delta\le t_2\le T_0.       \tag{3}
$$

With a possible change in $K_\delta,\rho_\delta$, the requirement $\delta\le t_1$ in (3) can be dropped whenever

$$
               \int |k_{ss}+k^3/2|\,ds\bigg|_{t=0}\le \eta_\delta K^4
$$

for some sufficiently small $\eta_\delta>0$ depending only on $c,C,T_0,\delta$. In particular it suffices to have $\int(k_{ss}+k^3/2)^2\,ds\le(\eta_\delta^2/C)K^7$ initially, by Cauchy–Schwarz and (1).

The companion [explicit radius calculation](ExplicitPhaseRadius.md) gives a formula for $\rho$ in (2). The large-$K$ thresholds come from compactness. These results concern the one-scale regime (1). For a formulation invariant under parabolic dilation, set $t_{\rm phys}=\lambda^4 t$, $X_{\rm phys}=\lambda X$ and apply the theorem to $X$. In particular (1) in those units requires length comparable to $\lambda K$ and stress comparable to $(K/\lambda)^2$ in the original units throughout a slab of duration $\lambda^4 T_0$. A long periodic strand with ends on a different stress scale, a slab too short for this normalization, or a stress passing through zero falls outside this obstruction.

## 2. Inputs and endpoint traces

Take any sequence as in (1) with $K=K_j\to\infty$. We recall precisely the results used from the two phase papers linked above. Suppress $j$ in some formulas for the smooth sequence. Write

$$
 \begin{gathered}
 \epsilon=K^{-2},\quad \sigma=s/K,\quad D=\partial_\sigma,\quad
 u=k/K,\quad p=k_s/K^2,\\
 e=u^2/2,\quad \mu=e+\epsilon^2,\quad
 f=(k_{ss}+k^3/2)/K,\quad S=(e^2+p^2)^{1/2}.
 \end{gathered}
$$

The unit-period variable $y$ is defined by $d\sigma=g\,dy$ with
$m_j=\int\mu\,d\sigma$ and $g=m_j/\mu$. The clock is

$$
 d_j=\int f^2\,d\sigma,\quad \Delta_j=T_0+\int_0^{T_0}d_j\,dt,\quad
 \tau_j(t)=\frac{t+\int_0^t d_j\,dt}{\Delta_j},\qquad
 \alpha_j=\frac{dt}{d\tau}=\frac{\Delta_j}{1+d_j}.
$$

Both $m_j$ and $\Delta_j$ are bounded above and away from zero. After the choice of tangential velocity $V$ and spatial origin in the macroscopic phase limit, the translated curves $X_j$ in units $1/K_j$ obey

$$
 (X_j)_t=-fN+VT,\qquad
 u_t=-\epsilon D^2f-u^2 f/\epsilon+Vp/\epsilon,\quad
 \epsilon Du=p,\quad \epsilon Dp=-ue+\epsilon f .
$$

Here $t$ derivatives use the $y$ coordinate. Put

$$
 q_j=\frac{\alpha_j}{m_j}(pf-\epsilon u Df+\mu V).
$$

The $q_j$ are uniformly bounded in $L^\infty_\tau BV_y$ and in $L^\infty$. Along a subsequence $q_j\rightharpoonup^*q$ in $L^\infty$, the inverse clocks converge uniformly to a Lipschitz nondecreasing function $t(\tau)$ from $[0,1]$ onto $[0,T_0]$, and $\alpha_j\rightharpoonup^*\alpha=t'$. We have $m_j\to m$ and $X_j\to X$ uniformly in the clock, with $X$ jointly continuous and uniformly Lipschitz in $y$. The following hold in the limit.

* $q_y\ge -C_1\,dy$ as a spatial measure almost everywhere in time, from the local energy balance in the clock.
* On any open interval of constant physical time, $X_\tau=q X_y$, with $X$ Lipschitz there up to both ends.
* Put $B=\{\alpha>0\}$. At almost every time of $B$ some subsequence has bounded $d_j$. Along any sequence of clock times converging to a fixed clock time with bounded $d_j$, spatial stress recovery gives, on a further subsequence, uniform convergence $S_j\to S_*$ with $c\le S_*\le C$ and $|X_y|=m/S_*$ at that time.

Let $P_0$ be the period of the unforced oscillator $U''=-U^3/2$, $U(0)=\sqrt2$, $U'(0)=0$, and $b>0$ the mean of $U^2/2$. By exact phase coordinates, $t$ is strictly increasing on $I=\{0<t(\tau)<T_0\}$ with $\alpha>0$ almost everywhere there. For $\tau\in I$ the image of $X(\cdot,\tau)$ is precisely the image of a continuous curve $Y(\cdot,t(\tau))$ of fixed period $\mathcal P>0$. In its spatial coordinate $a$, writing $Y_a=r\xi$, $|\xi|=1$, we have

$$
 0<r_-\le r\le r_+<\infty,\qquad
 Y_t=-3b r^{-2}(\xi/r)_a,\qquad Y_t,Y_{aa}\in L^2_{\rm loc}             \tag{4}
$$

on interior physical times. The energy law is

$$
 -\frac{d}{dt}\int \frac{da}{r}
    =3b\int\left(\frac{2r_a^2}{r^7}+\frac{|\xi_a|^2}{r^5}\right) da .
$$

The energy is locally absolutely continuous and bounded. Thus the right side is integrable on the entire open time interval. By (4), $Y_{aa},Y_t$ are globally square integrable there. The change of variables in equation (11) of exact phase coordinates is used on $B$ only. Its pushforward in physical time gives (4).

We record the trace consequences. The spatial Lipschitz bound and continuity in time into $L^2$ extend $Y$ continuously with uniform spatial convergence to both endpoints. Moreover $V_*=Y_a$ belongs to $C([0,T_0],L^2)$ since $V_*\in L^2_tH^1_a$ and $(V_*)_t\in L^2_tH^{-1}_a$. Indeed for finite Fourier truncations the oscillation of the squared $L^2$ norm of any tail is at most twice the product of its norms in these last two spaces, by time integration. Its mean squared norm also tends to zero. The bounds $r_-\le |V_*|\le r_+$ therefore extend to every time almost everywhere in space. Both $r$ and $\xi$ belong to $C_t L^2_a\cap L^2_tH^1_a$ on this closed interval, by smooth composition on the annulus. At the ends of $I$ the images of $X$ agree with the corresponding traces of $Y$ by continuity. We will still have to handle any extra clock segments outside $I$.

## 3. The limiting tangent is continuous up to the initial physical time

Regularity in (4) alone does not keep the endpoint trace from doubling back along a line. The following argument uses the coupled equations in reverse time.

Choose any interior $t_*$ with $V_*(\cdot,t_*)\in H^1$, and set $z=t_*-t$, $A=3b r^{-4}$, $0<\lambda\le A\le\Lambda$. On $0\le z\le t_*$,

$$
 (V_*)_z=\partial_a[A(r\xi_a-r_a\xi)],\qquad
 r_z=-(A r_a)_a-Ar|\xi_a|^2,\qquad
 \xi_z=(A\xi_a)_a+A|\xi_a|^2\xi.                                      \tag{5}
$$

In fact $Y_z=A(r\xi_a-r_a\xi)$. Apply the norm and normalization maps to $V_*$, using $\xi\cdot\xi_a=0$. In the direction equation the two terms $A r_a\xi_a/r$ of opposite sign cancel.

Here and below the following product and chain rule justifies the weak calculations. If bounded fields $v$ have spatial derivatives in $L^2$ and $v_z=\partial_a F+G$ with $F\in L^2$, $G\in L^1$, then for smooth $h$ with bounded first and second derivatives on the relevant range,

$$
 (h(v))_z=\partial_a(Dh(v)F)-D^2h(v)[v_a,F]+Dh(v)G .
$$

This holds locally by simultaneous space-time convolution of $v,F,G$, strong $L^2$ convergence of spatial derivatives and fluxes, and strong $L^1$ convergence of the sources. Bounded coefficients converge almost everywhere on a subsequence. For (5) extend the maps smoothly through the interior of the forbidden small disk before convolution. A time integral of a spatially tested identity extends to the endpoints by the continuous $L^2$ traces when the terms on its right are integrable. This also applies to several fields together and to local real-valued lifts used below.

### 3.1 A continuous comparison angle

At $z=0$, $\xi$ has a continuous $H^1$ angle $\theta_0$ on the lift, with increment $2\pi n$ per period for some integer $n$. One may take an initial angle at one point and integrate $\det(\xi,\xi_a)$. We construct a continuous angle $\theta$ on the entire closed cylinder with the same lift increment and initial value, such that

$$
                   \theta_z=(A\theta_a)_a,\qquad \theta_a\in L^2 .       \tag{6}
$$

This step only uses measurability and uniform ellipticity of $A$.

Take smooth periodic approximations $A_i\to A$ almost everywhere with the same ellipticity bounds, and smooth approximations of $\theta_0$ converging in $H^1$ on one period with the same increment. Solve (6) for the smooth data and coefficients. We give details of the linear facts used here. For a smooth positive coefficient the periodic problem, after subtraction of the fixed affine part, is obtained by Fourier truncation. Multiplying the equation differentiated $j$ times in space by the corresponding derivative, integrating by parts and using Young's inequality gives, for $v$ the periodic part,

$$
 \frac{d}{dz}\|v\|_{H^j}^2+\lambda\|v_a\|_{H^j}^2
 \le C_{i,j}(1+\|v\|_{H^j}^2).
$$

All terms where a derivative lands on the coefficient contain at most $j$ derivatives of $v$ in the flux. The same bound holds for $p_z=(A_i p)_{aa}$ using flux $A_i p_a+(A_i)_a p$. These estimates at all orders, the equations for time derivatives and a diagonal limit of the truncations give smooth solutions. For (6) with $j=0$ the divergence flux gives a bound independent of $i$ on the $L^2$ norm of $\theta_{i,a}$ in space-time, since only the constant affine slope enters besides $v_a$. The mean of the periodic part is constant in time.

To get uniform spatial continuity let $m_i=\theta_{i,a}$. Then $(m_i)_z=(A_i m_i)_{aa}$. Let $p_i$ solve the latter equation from $\sqrt{1+m_i(\cdot,0)^2}$. The smooth maximum principle gives $|m_i|\le p_i$ by applying it to $p_i\pm m_i$, with a decaying exponential factor to make the zeroth order coefficient negative. The initial $L^2$ norms of $p_i$ are uniformly bounded.

For $0<h<\min(1,\mathcal P/4)$ and a center $a_0$ use

$$
 B(x,\ell)=e^\gamma \left(\frac{h^2}{h^2+\ell}\right)^\nu
                  \exp\!\left(-\frac{\gamma x^2}{h^2+\ell}\right),
 \qquad 0<\gamma\le\frac1{4\Lambda},\quad 0<\nu\le\min(2\lambda\gamma,1/4).
$$

For every $\lambda\le A'\le\Lambda$, with $D_0=h^2+\ell$,

$$
 \frac{B_\ell-A' B_{xx}}{B}
      =\frac{2A'\gamma-\nu}{D_0}
       +(\gamma-4A'\gamma^2)\frac{x^2}{D_0^2}\ge0 .
$$

Periodize $B$ in $x=a-a_0$ by summation. The periodization $B_{\rm per}$ dominates the indicator of $|a-a_0|\le h$ at $\ell=0$. At a terminal reverse time $z_1$ use $B_{\rm per}(a-a_0,z_1-z)$ to test $p_i$. The paired integral is nonincreasing since the adjoint expression is $-B_\ell+A_i B_{xx}\le0$. Thus

$$
 \int_{|a-a_0|\le h}|m_i(a,z_1)|\,da
 \le \|p_i(\cdot,0)\|_2\,\|B_{\rm per}(\cdot,z_1)\|_2
 \le C_2 h^{2\nu}(h^2+z_1)^{1/4-\nu}\le C_3h^{2\nu}.                 \tag{7}
$$

Indeed the unscaled periodized Gaussian has bounded supremum for $D_0\le 1+T_0$ and integral $O(\sqrt{D_0})$ per period. The estimate includes $z_1=0$.

This uniform spatial modulus and the bound on the mean give uniform bounds on compact lifts. Testing (6) against a spatial bump of fixed width gives a uniform $1/2$-Hölder time bound on the averages, by the space-time bound on $\theta_{i,a}$. Taking the width small and then the time difference small proves time equicontinuity. A locally uniform limit, with weak $L^2$ convergence of spatial derivatives, solves (6) since $A_i$ converges boundedly almost everywhere. The angle is continuous all the way to $z=t_*$.

### 3.2 Why the comparison angle gives the actual direction

Put $\eta=(\cos\theta,\sin\theta)$, $D_1=\xi-\eta$ and $Q=|D_1|^2/2=1-\xi\cdot\eta$. By (5), (6), and the chain rule,

$$
 \eta_z=(A\eta_a)_a+A|\theta_a|^2\eta,\qquad
 Q_z-(A Q_a)_a=A\big[-|(D_1)_a|^2+(|\xi_a|^2+|\theta_a|^2)Q\big].      \tag{8}
$$

The coefficient $|\xi_a|^2$ is only integrable. We eliminate it with the equation for $r$.

By uniform continuity on compact lifts, subdivide the time interval into finitely many pieces so that on each piece there is a finite nonnegative smooth spatial partition of unity $\{\chi_i\}$ with each support in a lifted interval where $|\theta-\theta_i^*|\le\pi/8$ for some constant $\theta_i^*$. For each chart put

$$
 w=w_i(\theta)=\sec(2(\theta-\theta_i^*)).
$$

One can extend it smoothly outside a neighborhood of the indicated range. On the support in question

$$
            1\le w\le\sqrt2,\quad |w'/w|\le2,\quad w''=4w+2(w')^2/w .
$$

For $\chi=\chi_i$, the exact integrated product identity is

$$
\begin{aligned}
 \frac d{dz}\int r\chi Qw\,da
  &=\int A\chi_a\{r_a Qw-r(Qw)_a\}\,da\\
  &\quad+\int Ar\chi\left[-w|(D_1)_a|^2+
             (w-w'')Q|\theta_a|^2-2w'\theta_a Q_a\right] da .
\end{aligned}\tag{9}
$$

Indeed the flux from $r_z$ contributes $A r_a(\chi Qw)_a$, and that from $(Qw)_z$ contributes $-A(r\chi)_a(Qw)_a$, giving the first line. The term $-Ar|\xi_a|^2 Qw$ cancels its counterpart in (8). Every flux in this argument is square integrable and the remaining sources are integrable. The product rule above therefore gives (9) for absolutely continuous spatial integrals without differentiating $A$.

Since $|Q_a|\le\sqrt{2Q}|(D_1)_a|$, the mixed term is at most

$$
 \frac45 w|(D_1)_a|^2+\frac52\frac{(w')^2}{w}Q|\theta_a|^2 .
$$

Consequently the bracket is bounded above by
$-w|(D_1)_a|^2/5-wQ|\theta_a|^2$. Sum over the partition. For $J=\sum_i\int r\chi_i Q w_i\,da$, comparable to $\|D_1\|_2^2$, the first line of (9) in absolute value after summation is bounded by

$$
 C_4\int \left(|r_a|Q+\sqrt Q|(D_1)_a|+Q|\theta_a|\right)da .
$$

The last two terms are absorbed at the expense of $C_5J$ by Young's inequality. For the first use

$$
 \int |r_a|Q\,da
 \le \tfrac12\|r_a\|_2\|D_1\|_2\|D_1\|_\infty
 \le C_6\|r_a\|_2\|D_1\|_2(\|D_1\|_2+\|(D_1)_a\|_2).
$$

After absorbing a small multiple of $\|(D_1)_a\|_2^2$ we get
$J'\le C_7(1+\|r_a\|_2^2)J$. The coefficient is integrable. Starting from zero, Gronwall's inequality gives $D_1=0$ on this piece, and continuity into $L^2$ allows us to restart with zero for the next partition. Thus $\xi=\eta$ at every time as an $L^2$ trace.

In particular $Y(\cdot,0)$ cannot have image in a line. Otherwise $\xi(\cdot,0)$ would be parallel to the line almost everywhere, and its continuous representative would be one constant unit vector, contradicting $\int r\xi\,da=0$ and $r\ge r_->0$. This gives a disk of positive radius in the hull of the initial **phase trace**. Possible extra initial clock times are handled in Section 5.

## 4. Strict nesting of the phase hulls

For a unit vector $e_0$, the scalar projection $v=e_0\cdot Y$ in reverse physical time $z=T_0-t$ satisfies

$$
 v_z=A v_{aa}+\beta v_a,\qquad
 A=3b r^{-4},\quad \beta=-6b r^{-5}r_a,\quad
 0<\lambda\le A\le\Lambda,\quad \beta\in L^2.                            \tag{10}
$$

The function is continuous, $v_a$ is bounded, and $v_z,v_{aa}$ are in $L^2$. We give a direct proof of the comparison needed at this regularity.

### 4.1 A contact-set estimate

On a space-time rectangle of spatial interval $[-R,R]$ let $w$ be smooth, nonpositive on the initial and lateral edges, with positive maximum $M$. For $|p|\le M/(4R)$ and $M/3\le H\le 2M/3$, the first time when $\max_x(w(x,z)-px)$ reaches $H$ gives a spatially interior point with

$$
        w_x=p,\quad w-xw_x=H,\quad w_z\ge0,\quad w_{xx}\le0 .
$$

The map $(x,z)\mapsto(w_x,w-xw_x)$ has Jacobian $w_{xx}w_z$. Thus on the closed set $\mathcal C$ given by $w_z\ge0$, $w_{xx}\le0$, $|w_x|\le M/(4R)$,

$$
 \frac{M^2}{6R}\le\int_{\mathcal C}|w_{xx}|w_z
             \le\frac1{4\lambda}\int_{\mathcal C}(w_z-Aw_{xx})^2 .     \tag{11}
$$

For the area estimate one may cover $\mathcal C$ by grid squares touching it and approximate the map on each by its differential. The image lies in a parallelogram enlarged by a disk of radius $o(1)$ times the mesh, uniformly by continuity of the derivative. Summing and taking the mesh to zero gives the first inequality. One can also use (11) with the positive part of the last expression before squaring since it is nonnegative on $\mathcal C$.

First take a smooth periodic function $v$ on a short time slab, subtract its initial maximum and denote its positive maximum on the slab by $M$. If $M>0$, center a spatial lift of radius $R=\mathcal P$ at a point attaining that maximum. Apply (11) to $w=v-Mx^2/R^2$ in this lift. It still has maximum $M$, and $|v_x|\le 9M/(4R)$ on $\mathcal C$. With $f_v=v_z-Av_{xx}-\beta v_x$ and slab duration $\ell$ this gives

$$
 \frac{M^2}{6R}\le C_8\left(\int |f_v|^2+
                \frac{M^2}{R^2}\int|\beta|^2+
                \frac{M^2\ell}{R^3}\right).                            \tag{12}
$$

The integrals on the right are over the lift, hence twice the integrals over the circle. Divide an interior interval into finitely many slabs small enough to absorb the last two terms, possible by absolute continuity of the integral.

For the solution of (10) take smooth periodic space-time mollifications inside a slightly larger interior interval. They converge uniformly and their time and second spatial derivatives converge in $L^2$. Their first spatial derivatives are uniformly bounded and converge almost everywhere along a subsequence. Therefore their residual $f_v$ tends to zero in $L^2$ by dominated convergence for the drift term. Passing to the limit in (12) shows that the maximum cannot increase. Negation gives the minimum principle. Both extend to the endpoints by continuity.

### 4.2 Propagating positivity with an integrable squared drift

Only the weak principle is needed for (2). For (3) we prove strictness. On a scaled cylinder $|x|\le4$, $0\le z\le1$, let $v$ be a nonnegative solution as in (10) with $v(\cdot,0)\ge1$ on $[-1,1]$. The cylinder may be taken inside a larger open domain. Then

$$
 \int |\beta|^2\le\epsilon_0\quad\Longrightarrow\quad
             v(x,1)\ge c_0>0\quad(|x|\le2),                             \tag{13}
$$

with constants depending only on $\lambda,\Lambda$. To see this, set

$$
 B_*(x,z)=e^{-Lz}(1+8z-x^2)_+^4.
$$

This is a subsolution for the principal part with sufficiently large $L$. Where $d=1+8z-x^2>0$ the sign of $(B_*)_z-A(B_*)_{xx}$ is the sign of
$-Ld^2+(32+8A)d-48A x^2$. For small $d$ use $x^2\ge1-d$ and for the rest choose $L$ large. The function vanishes on the lateral boundary and is positive on $[-2,2]$ at the final time.

For smooth approximations $v_i$ as above take $w=B_*-v_i-o(1)$ where the subtracted constant covers the uniform error on the parabolic boundary. In (11) with $R=4$, on the contact set,

$$
 w_z-Aw_{xx}\le |\beta|\big(M/16+\|(B_*)_x\|_\infty\big)+|f_{v_i}|.
$$

The argument in (11) applies to this $C^2$ function. After absorption and passage to the limit, $\sup(B_*-v)_+\le C_9\|\beta\|_2$ for small drift norm. Choose $\epsilon_0$ so that this error is less than half the final positive minimum of $B_*$ on $[-2,2]$. This proves (13). By homogeneity any positive lower bound can replace $1$, with the conclusion scaled accordingly.

In the unscaled coordinates at radius $h$ and time duration $h^2$, the squared drift norm in (13) is

$$
             h^{-1}\int_{z_0}^{z_0+h^2}\int_{|a-a_0|\le4h}|\beta|^2 .
$$

For almost every interior time $z_*$, uniformly in $a_0$, we have

$$
 \int_{z_*}^{z_*+(\mathcal P+1)h}\int_{|a-a_0|\le4h}|\beta|^2=o(h).
                                                                            \tag{14}
$$

Indeed take a right Lebesgue point of $z\mapsto|\beta(\cdot,z)|^2$ in $L^1_a$. The integrated $L^1$ variation from this slice is $o(h)$, and the integrals of the fixed slice over arcs of length $8h$ tend uniformly to zero. The Lebesgue point statement follows also by applying scalar differentiation to the $L^1$ distances from a countable dense family in $L^1$.

Suppose a nonnegative solution is positive somewhere at an interior time. Choose a slightly later time $z_*$ as in (14) where positivity still holds on an open arc. Start with a closed subarc of radius $h$ there on which the lower bound is positive. By (13), after time $h^2$ the arc can be enlarged by $h$ at both ends while retaining a positive lower bound. Repeat, applying (13) at all centers whose $h$-arcs lie in the previously reached arc. At most $\lceil\mathcal P/h\rceil$ steps cover the whole circle. For small $h$ all these cylinders are covered by (14) in time, with the required smallness for every center. The product of the finitely many positive factors still gives a positive lower bound. The total time can be made arbitrarily short, and the weak minimum principle preserves the bound thereafter.

For any two distinct reverse times, apply the argument to the earlier spatial maximum minus the projection, using a slightly later interior starting time if necessary. A nonconstant earlier slice yields a strictly smaller maximum at the later time. Even if the initial reverse slice happened to be constant, the weak principles would force it to stay constant. This is impossible by the noncollinearity at $t=0$ proved in Section 3. Hence for every direction the support function of the phase hull is strictly increasing in physical time, including the endpoints. Compactness of the unit circle gives strict inclusion with a positive disk margin for each fixed pair of distinct physical times.

## 5. Stopped physical time at the endpoints

An interval outside $I$ may still have positive clock length. The equation $X_\tau=qX_y$ on such an interval alone gives inclusion of later hulls in earlier ones. It would be unsafe to infer equality from this transport equation alone. We construct an extra phase label to handle the terminal interval.

### 5.1 A monotone microscopic label with controlled flux

On the annulus $c\le S\le C$ use a nonnegative smooth function $\chi$ of $u$ supported in $(\gamma,2\gamma)$ with $0<\gamma$ and $2\gamma^2<c/2$, normalized by $\int\chi\,du=bP_0$. Set $C_0(u,p)=\chi(u)\mathbf{1}_{p>0}$. On a neighborhood of the annulus this is smooth with $\partial_p C_0=0$, because $|p|$ is bounded below wherever the cutoff can be nonzero. The closed one-form $C_0\,du$ integrates to $bP_0$ on one positively timed unforced oscillator cycle. In fact the increasing branch crosses the entire support exactly once. On the spatial lift times the time interval let $A_j$ be a real primitive of the pullback of $\epsilon C_0\,du$, fixed to be zero at $(y,\tau)=(0,0)$. Smoothness and simple connectedness on the lift suffice.

Thus

$$
 \begin{gathered}
 (A_j)_\sigma=C_0 p,\qquad
 (A_j)_y=g C_0 p\ge0,\\
 (A_j)_\tau-q_j(A_j)_y=
 \alpha_j C_0\left[-\epsilon^2 D^2 f-u^2 f+
                        \frac{-p^2 f+\epsilon u p Df}{\mu}\right].
 \end{gathered}\tag{15}
$$

The spatial derivative in $y$ is uniformly bounded since $\mu$ is bounded below on the cutoff. The increment per spatial period is constant in time and uniformly bounded. These statements do not require pointwise control on $f$.

Test the right side of (15) against a smooth periodic $\psi(y)$ using $dy=\mu\,d\sigma/m_j$. Two integrations by parts give exactly

$$
 -\frac{\alpha_j}{m_j}\int f\left[
  (\epsilon D)^2(\mu C_0\psi)+
   \epsilon D(u p C_0\psi)+(\mu u^2+p^2)C_0\psi\right]d\sigma .            \tag{16}
$$

We have $\epsilon D\psi=\epsilon\mu\psi_y/m_j$,
$(\epsilon D)^2\psi=\epsilon up\psi_y/m_j+\epsilon^2\mu^2\psi_{yy}/m_j^2$,
$\epsilon Du=p$ and $\epsilon Dp=-ue+\epsilon f$. Since $\partial_p C_0=0$ throughout the annulus, the bracket in (16) is bounded by $C_{10}\|\psi\|_{C^2}(1+\epsilon |f|)$. Consequently (16) is bounded by

$$
 C_{11}\|\psi\|_{C^2}(\alpha_j\sqrt{d_j}+\epsilon\alpha_j d_j).          \tag{17}
$$

The right side is uniformly bounded in the clock. The bound holds for compactly supported tests on a fixed spatial lift as well. Together with the spatial Lipschitz estimate this gives local uniform compactness of $A_j$, by testing with fixed-width bumps and then letting the width decrease. The additive constants are controlled by the normalization at one point.

Take a locally uniform limit $A_0(y,\tau)$. On any closed interval of stopped physical time, the time integral of (17) tends to zero, by Cauchy–Schwarz, $\int\alpha_j\to0$ there and $\alpha_j d_j\le\Delta_j$. In the transport term, replace $(A_j)_y$ by $(A_0)_y$ using integration by parts against $q_j\psi$ and the uniform spatial variation bound. The remaining term converges by weak-star convergence of $q_j$. Hence

$$
                 (A_0)_\tau=q(A_0)_y                                   \tag{18}
$$

on the interior of such intervals. This yields a jointly Lipschitz representative there, up to the ends by continuity.

### 5.2 Identification on good slices and passage to the boundary

At any slice put $I_j=\int|f|\,d\sigma$ and use the ordinary angular oscillator coordinate

$$
 u=\sqrt S\,U(\phi),\qquad p=S U'(\phi),\qquad
      \epsilon D\phi=\sqrt S-\frac{\epsilon U(\phi)f}{2S}.
$$

The differential formula follows from the two equations for $Du,Dp$, including by the second equation at $U'=0$. On the annulus $C_0\,du-b\,d\phi$ is exact with a bounded primitive. Indeed the two periods agree around a generating cycle, and $S,\phi\bmod P_0$ are smooth annular coordinates. In particular the spatial increment of $A_j$ is $b\epsilon n_j P_0$, where $n_j$ is the winding of $\phi$ from Section 2 of exact phase coordinates. Hence it tends to $\mathcal P$. For any subinterval of one spatial period we have

$$
 A_j(y_2)-A_j(y_1)
   = b\int_{\sigma(y_1)}^{\sigma(y_2)}\sqrt S\,d\sigma
                             +O(\epsilon(1+I_j)).
$$

Let $H_0$ be a periodic primitive of $U^2/2-b$. Integrating $\epsilon D(H_0(\phi))$ on the same interval replaces $b\sqrt S$ by $e/\sqrt S$ at the same cost. Replacing $e$ by $\mu$ costs $O(\epsilon^2)$. Thus

$$
 A_j(y_2)-A_j(y_1)
       =m_j\int_{y_1}^{y_2} S^{-1/2}dy +O(\epsilon(1+I_j)).                 \tag{19}
$$

The corresponding displacement is controlled even if the stress has no continuous limit on this slice. Indeed put $W=eT+pN$ and let $J_0$ denote rotation to the left by $\pi/2$. The Frenet equations give $DW=fN$. Thus

$$
 X_j(y_2)-X_j(y_1)
    =\int_{\sigma(y_1)}^{\sigma(y_2)}
              \left(e\frac{W}{S^2}-\epsilon (Du)\frac{J_0 W}{S^2}\right)d\sigma .
$$

Integrating the second term by parts costs $O(\epsilon(1+I_j))$, since $u$ is bounded and $|D(W/S^2)|\le C_{12}|f|$. The norm of the first integral is at most $m_j\int_{y_1}^{y_2} S^{-1}dy$. By (19) this gives

$$
 |X_j(y_2)-X_j(y_1)|
 \le c^{-1/2}\big(A_j(y_2)-A_j(y_1)\big)+O(\epsilon(1+I_j)).
$$

Consequently at any limit of clock times with $\epsilon I_j\to0$ we obtain

$$
 |X(y_2)-X(y_1)|\le c^{-1/2}\big(A_0(y_2)-A_0(y_1)\big)
                      \qquad(y_1<y_2).                                  \tag{20}
$$

Concatenation covers intervals longer than one period. This applies in particular to all good slices of Section 2 since $I_j\le\sqrt{C d_j}$ along the approximating subsequence.

Good slices are dense in $I$ by Section 2. Therefore the inequality in (20) holds at the two ends of $I$ by continuity. At the start $\tau_+$ of any terminal stopped interval there is consequently a Lipschitz $\mathcal P$-periodic function $Z$ with

$$
                         X(y,\tau_+)=Z(A_0(y,\tau_+)).
$$

Indeed $A_0$ is continuous, nondecreasing, onto the lift, and $X$ is constant on each fiber by (20). The same representation at $\tau=0$ holds for sequences satisfying $\epsilon I_j(0)\to0$.

### 5.3 Propagation on the stopped intervals

For a periodic Lipschitz scalar field $v$ satisfying $v_\tau=qv_y$, one has

$$
 \frac d{d\tau}\int v^2\,dy
       =-\int v^2\,dq\le C_1\int v^2\,dy
$$

by spatial integration by parts for $BV$ functions at almost every time. Here $dq$ is the spatial derivative measure. In particular zero data remain zero. Applying this to the positive part of a projection minus its initial maximum shows hull inclusion in the earlier hull throughout a stopped interval. The positive-part rule follows by smooth approximation or by the Lipschitz chain rule.

On the terminal interval each smooth periodic approximation to $Z$ composed with $A_0$ solves the same transport equation by (18). Applying the estimate to differences with $X$ and taking uniform limits shows $X=Z(A_0)$ throughout. Since $A_0$ has positive increment, it remains onto modulo its period. Thus the entire image at the terminal trace is preserved. If $\epsilon I_j(0)\to0$, the same proof preserves the image on the initial stopped interval. In general, every hull in the initial stopped interval still contains the hull at its **end** by the positive-part comparison. This direction suffices for (2).

## 6. Return to the original curves

The hulls in the limiting clock all contain the phase hull at $t=0$, by Sections 4 and 5. It contains a disk of some radius $R>0$ by Section 3. Uniform convergence $X_j\to X$ implies uniform convergence of the support functions in clock time and direction. Every hull in the translated rescaled sequence therefore contains the concentric disk of radius $R/2$ for all sufficiently large $j$. Undoing the common translation and scale proves (2) by contradiction. If there were no uniform positive choice, we could take $K_j\to\infty$ with no common disk of radius $K_j/j$, contradicting this subsequence conclusion.

For (3), in any hypothetical contradicting sequence choose the two times and pass to limits of both clock values. Uniform convergence of the inverse clocks preserves the prescribed physical time gap and the lower bound on the first time. The two limiting images thus agree with the corresponding phase images, including at $T_0$. The strictly positive support margin from Section 4 survives uniform convergence. This contradicts failure with margins $K_j/j$ and proves the uniform assertion.

Finally, if the version allowing $t_1=0$ under the small initial force condition were false, choose counterexamples with $K_j\ge j$, $\eta_\delta=1/j$ and margin $K_j/j$. These have

$$
 \epsilon I_j(0)=K_j^{-4}\int |k_{ss}+k^3/2|\,ds\bigg|_{t=0}\le1/j .
$$

The extra initial image conclusion of Section 5 now applies even when the first times tend to zero. The same support argument gives the contradiction.

This proves an obstruction for a family of possible constructions of migration. The [Lean proof](../../PhaseHulls/README.zh.md) gives the [common disk](../../PhaseHulls/Research/CommonDisk/README.zh.md) and [strict inclusion](../../PhaseHulls/Research/StrictHulls/README.zh.md) under (1). The common disk requires no initial force bound. Strict inclusion with the earlier time allowed to approach zero uses one of the stated initial bounds. Smoothness on the closed slab includes a local smooth extension at its initial slice. The evolution equation is required only on the slab. No obstruction outside (1) is asserted.
