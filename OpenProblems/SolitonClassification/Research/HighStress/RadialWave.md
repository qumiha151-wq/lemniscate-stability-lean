# Closed expanders with a straight segment in the slow limit

For a smooth unit-speed planar immersion let $T=X_s$, $N=JT$ with $J$ the positive quarter rotation, and $T_s=kN$. Use the pure expander normalization
$$
             F=k_{ss}+k^3/2=-X\cdot N,\qquad G=X\cdot T,
 \qquad S=(k^2/2)T+k_sN,\qquad A^2=\max |S| .
$$
Let $P$ be the least period of $U''=-U^3/2$, $U(0)=\sqrt2$, $U'(0)=0$, and put $\gamma=P^{-1}\int_0^P U^2/2$, $\omega=\sqrt{\gamma/3}$.

**Theorem.** There is a sequence of smooth closed pure expanders with turning number one, $A\to\infty$, length $L$ and number of sign-changing curvature zeros $N_0$ satisfying
$$
 \frac{L}{A}\longrightarrow 2\sqrt{3\gamma}(1+1/\gamma),
 \qquad
 \frac{N_0}{A^2}\longrightarrow \frac{\pi}{P\omega}=\sqrt{\frac{3\pi}{8}}.  \tag{1}
$$
In particular the lower bound on $N_0/A^2$ for closed curves in [ShortPeriodClassification.md](ShortPeriodClassification.md) is sharp, even at turning number one. The sequence contains infinitely many different primitive similarity classes.

There are length scales $R\to\infty$ with $A/R\to1/\sqrt{3\gamma}$. In $X/R$ and $s/R$, the limiting path consists of a straight trip from one end of the diameter $[-1,1]$ to the other at speed one, and a return along that diameter at speed $\gamma$. The normalized stress $S/R^2$ vanishes on the entire first trip and is nonzero inside the return. This realizes an open interval of zero limiting stress of positive scaled length. We make no assertion of embeddedness.

We prescribe a reflection point near the center and a long nearly straight arc. The real growing mode near the straight solution controls where the curve leaves the ray. An independent decaying mode adjusts its angle. A frozen transition forces the next portion onto the incoming direction, where the curvature oscillates rapidly. Three continuous scalar conditions give the second reflection point and exact closure.

## 1. Boundary data on a long radial arc

The support equations with $v_0=k_s$ are
$$
          k_s=v_0,\qquad (v_0)_s=F-k^3/2,\qquad
          F_s=kG,\qquad G_s=1-kF .                                    \tag{2}
$$
They reconstruct the position from $X=GT-FN$ by solving for the tangent. Solutions exist for all finite arclengths since $|X_s|=1$ and $S_s=FN$ bound $X,S$ on compact intervals. We fix $T(0)=(1,0)$ and write $\theta$ for its real lifted angle with $\theta(0)=0$.

Choose a small positive constant $\lambda$, later fixed. For $R$ large put
$$
 \rho=(1+s)^{1/3},\quad t=\tfrac34(\rho^4-1),\quad
 D=t(R),\quad \delta=\rho^{-4},\qquad
 y=(k/\rho,v_0/\rho^2,F/\rho^3),\quad q=G/\rho^3 .
$$
Dots in this section mean $t$ derivatives. Then
$$
 \dot y_1=y_2-\delta y_1/3,\quad
 \dot y_2=y_3-y_1^3/2-2\delta y_2/3,\quad
 \dot y_3=qy_1-\delta y_3,\quad
 \dot q=\delta(1-q)-y_1y_3,\qquad \dot\theta=y_1 .                     \tag{3}
$$
We impose, for $|c|\le\lambda$,
$$
       q(0)=0,\qquad y_1(0)=c,\qquad y_2(0)=0,\qquad
       l(y(D))=\lambda,\qquad l(y)=(y_1+y_2+y_3)/3.                     \tag{4}
$$

### A uniform inverse

The straight solution has $y=0$, $q=q_0=1-\rho^{-3}$. Let $B(t)y$ be the linear part of the first three equations at that solution. As $t\to\infty$, $B(t)$ tends to $B_\infty y=(y_2,y_3,y_1)$. Fix $0<\mu<1/2$ and write
$$
      h_D(t)=e^{-\mu t}+e^{-\mu(D-t)},\qquad
      \|y\|_D=\sup_{[0,D]}|y|/h_D .
$$
For all sufficiently large $D$,
$$
 \|y\|_D\le C\left(|y_1(0)|+|y_2(0)|+|l(y(D))|
                              +\|\dot y-B(t)y\|_D\right).              \tag{5}
$$
If false, take $D\to\infty$ with left side one and right data tending to zero. Center at a maximizing point $t_D$ and divide the function by $h_D(t_D)$. The resulting functions are bounded by $e^{\mu |t-t_D|}$, and their equations give compactness on bounded translated intervals. The limiting solution has norm one at the marked point.

If the marked points stay near zero, the limit is a solution of the linear equation on $[0,\infty)$ decaying at infinity, with $y_1(0)=y_2(0)=0$. In the original variable this means $k'''=sk$, $k(0)=k'(0)=0$. A nonzero second derivative at zero forces growth at least quadratic, by positivity after choosing its sign. This contradicts decay. If the marked points recede from both ends, the limiting equation on the line has matrix $B_\infty$ with eigenvalues $1,(-1\pm i\sqrt3)/2$. The two-sided growth bound excludes all its modes. If the marked points stay near $D$, the limit on a left half-line can have only the growing real mode, and the condition $l(y)=0$ at its right endpoint excludes that mode too. This proves (5). Vanishing kernel for the three scalar boundary conditions gives solvability with arbitrary continuous forcing and arbitrary boundary data by the finite-dimensional linear initial value problem.

### The nonlinear arc

For a given $y$ solve the last scalar equation for $q$ in (3) with zero initial value. The integral formula gives
$$
              |q-q_0|\le\int_0^t |y_1y_3|\,dt\le C\|y\|_D^2
$$
since $\int_0^D h_D^2$ is uniformly bounded. The difference of two such corrections is bounded by $C(\|y\|_D+\|\widetilde y\|_D)\|y-\widetilde y\|_D$. The nonlinear forcing in the first three equations is $(0,-y_1^3/2,(q-q_0)y_1)$. Its norm is at most $C\|y\|_D^3$ and its Lipschitz constant on a ball of radius $r$ is at most $Cr^2$. Applying the linear inverse with the boundary data (4) is therefore a contraction in a ball of radius $C_1\lambda$ for a sufficiently large fixed $C_1$ and all sufficiently small $\lambda$. It yields solutions with
$$
      \|y\|_D\le C_1\lambda,\qquad
      \|y-y^{\rm lin}\|_D\le C_2\lambda^3,                              \tag{6}
$$
where $y^{\rm lin}$ solves the linear problem with the same three boundary data. These solutions depend continuously on $D,c$ by continuous dependence of the linear inverse and the contraction, using $t/D$ to identify the domains locally.

For the linear solutions, as $D\to\infty$, we have uniformly in $|c|\le\lambda$
$$
        y^{\rm lin}(D)=\lambda(1,1,1)+o(1),\qquad
        \int_0^{D/2} y_1^{\rm lin}\,dt=c\,C_*+o(1),\quad C_*>0.         \tag{7}
$$
For the first statement, translate to $D$. By (5) the limit decays on the left half-line and $l=\lambda$ at its endpoint, giving exactly the real mode. For the second, take the limit on the initial half-line by the same bounds. The corresponding solution of $k'''=sk$, $k(0)=c$, $k'(0)=0$ is
$$
        k(s)=c\,f(s)/f(0),\qquad
        f(s)=\int_{\mathbb R} e^{-\xi^4/4}\cos(s\xi)\,d\xi .
$$
Indeed integration by parts gives the equation and repeated integration by parts gives rapid decay. Uniqueness among decaying solutions follows by the positivity argument in (5). The integral of $f$ on $[0,\infty)$ is $\pi$, as is seen by inserting $e^{-\eta s}$, integrating first in $s$ and letting $\eta\downarrow0$ in the resulting kernel $\eta/(\eta^2+\xi^2)$. Since $y_1\,dt=k\,ds$, the limit has $C_*=\pi/f(0)$. The bound by $C\lambda h_D$ on the first half justifies passage to the limit in the integrals. Compactness in $c$ gives uniformity.

Set $\beta_R=\theta(t=D/2)$ and $e_R=(\cos\beta_R,\sin\beta_R)$. By (6) and (7),
$$
 \begin{split}
  \beta_R&=C_*c+O(\lambda^3)+o(1),\qquad |\theta|\le C\lambda
                                  \quad(0\le s\le R),\\
  y(R)&=\lambda(1,1,1)+O(\lambda^3)+o(1),\qquad
  q(R)=1+O(\lambda^2)+o(1),\\
  \sup_{0\le s\le R}|X(s)/R-(s/R)e_R|&\longrightarrow0,\qquad
  \sup_{0\le s\le R}|S(s)|/R^2\longrightarrow0 .                      \tag{8}
 \end{split}
$$
Here the arguments $R$ mean evaluation at physical arclength $R$. For the position estimate, outside fixed-width ends in the $t$ coordinate the angle differs from $\beta_R$ by at most $C\lambda$ times an exponentially small factor in that width. The end portions have physical length $o(R)$ for every fixed width, and $X(0)$ is bounded. For the stress estimate use $\rho^2=O(R^{2/3})$ and (6).

From now on fix $\lambda$ so small that the two faces $c=\pm\lambda$ give strict opposite signs of $\beta_R$ bounded away from zero for large $R$, and the estimates at the beginning of the next section hold. All limits in $R$ are uniform in $|c|\le\lambda$.

## 2. The transition at radius $R$

Use the inner arclength $x=R^{1/3}(s-R)$ and define
$$
       K=k/R^{1/3},\quad V=k_s/R^{2/3},\quad
       Z=X/R,\qquad W=S/R^{2/3}=(K^2/2)T+VN .
$$
The equations are
$$
 K_x=V,\qquad V_x=-K^3/2-Z\cdot N,\qquad
 T_x=KN,\qquad W_x=-(Z\cdot N)N,\qquad Z_x=R^{-4/3}T.                  \tag{9}
$$
At $x=0$, (8) implies
$$
 W\cdot Z=K^2G/(2R)-VF/R=-\lambda^2/2+O(\lambda^4)+o(1)<-\lambda^2/4 .
$$
Also $Z=e_R+o(1)$, $T$ is close to $e_R$ and $\theta-\beta_R$ is strictly positive, bounded away from zero. Indeed $F/R=-Z\cdot N=\sin(\theta-\beta_R)+o(1)$ is close to $\lambda$, and both real angles are small.

On any fixed bounded $x$ interval to the right, (9) has compactness by its stress and position bounds. Along subsequences its limit has $Z$ frozen at a unit vector $E$, the limit of $e_R$. In that system
$$
             h=-W\cdot E,\qquad h_x=(E\cdot N)^2,\qquad
             h(0)\ge\lambda^2/4 .                                    \tag{10}
$$
The tangent can never equal $E$, since then $W\cdot E=K^2/2\ge0$. Its lifted angle relative to $E$ stays strictly between $0$ and $2\pi$.

### Escape on the negative projection side

For clarity we give the elementary estimates of the frozen equation needed here. They are the outgoing estimates in [FrozenScattering.md](../ReflectedScattering/FrozenScattering.md) and require no seam symmetry or numerical data. Write $A_f=|W|$, $e=W/A_f$, $\eta=E\cdot e$, $\zeta=E\cdot Je$, and
$$
 K=\sqrt{A_f}U(\phi),\qquad V=A_f v(\phi),\qquad
 u=U^2/2,\quad v=U',\qquad p=E\cdot N=v\eta+u\zeta .
$$
Here and below the prime on $U$ denotes the phase derivative. The oscillator oval $v^2+U^4/4=1$ has nonvanishing velocity and gives smooth circular coordinates wherever the stress is nonzero. Then
$$
 T=ue-vJe,\quad N=ve+uJe,\quad
 (A_f)_x=-pv,\quad e_x=-(pu/A_f)Je,\quad
 \phi_x=\sqrt{A_f}+Up/(2A_f).
$$
For $A_f\ge1$ we have
$$
 \begin{aligned}
 \big(h-\chi/\sqrt{A_f}\big)_x
     &=(1+\eta^2)/3+O(A_f^{-3/2}),\\
 \big(\sqrt{A_f}\zeta-\Psi/A_f\big)_x&=O(A_f^{-2}),\\
 \chi&=Uv(\eta^2-\zeta^2)/3+U^3\eta\zeta/3,\\
 \Psi&=U^3(\eta^2-\zeta^2/2)/6-Uv\eta\zeta/2 .
 \end{aligned}                                                        \tag{11}
$$
Indeed $(Uv)_\phi=3v^2-2$, $(U^3)_\phi=6uv$, giving $\chi_\phi=p^2-(1+\eta^2)/3$ and $\Psi_\phi=p(u\eta-v\zeta)+\zeta pv/2$. The latter equals $\sqrt{A_f}(\sqrt{A_f}\zeta)_x$. The displayed errors follow from the amplitude, direction and phase equations.

Every such frozen orbit has $h\to\infty$. Otherwise if $A_f$ reaches arbitrarily large $M$, it stays above $M/2$ for the next $M/2$ units of time since $|W_x|\le1$. The first equation of (11) contradicts boundedness of $h$. If $A_f$ is bounded, translates along the positive end admit a complete limiting solution with $h$ constant. Then $E\cdot N=0$ by (10), so $T$ is constant, $K=V=0$ and $h=0$, contradicting (10). Once $h$ is large, $A_f\ge h$ and (11) give at least linear growth of $h$ up to a bounded error. Hence the second error is integrable and $\sqrt{A_f}\,\zeta$ stays bounded. It follows that $e\to-E$. These conclusions are uniform for the compact set of limiting initial states. To see this, monotonicity and continuity give a common finite time of entry above any prescribed large $h$ by a finite cover. From that time (11) bounds the tail uniformly.

Consequently at an arbitrarily large fixed $x=D_1$ one can ensure, for all sufficiently large $R$,
$$
         |W|\ge H,\qquad |W|\le C_{D_1},\qquad |W/|W|+e_R|\le\eta_0,       \tag{12}
$$
where $H$ is any sufficiently large constant and $\eta_0>0$ is as small as desired. The inner stress stays bounded away from zero on $[0,D_1]$ by (10) and compactness. At $D_1$ the lifted direction $\psi$ of the stress, chosen by requiring $\theta-\psi\in[-\pi/2,\pi/2]$, is close to $\beta_R+\pi$ as a real number. Indeed the limiting tangent angle relative to the incoming ray is in $(0,2\pi)$, and the stress direction is near the negative ray. The lift cannot have acquired an additional full turn.

## 3. The returning wave

Now use the outer variables
$$
 \varepsilon=R^{-2},\qquad \tau=(s-R)/R,\qquad
 Y=X/R,\quad W_o=S/R^2,\quad w=|W_o|,\quad e=W_o/w,\qquad
 \eta=Y\cdot e,\quad\zeta=Y\cdot Je .
$$
The initial point from (12) is at $\tau_1=D_1 R^{-4/3}$. Its amplitude lies between $H\varepsilon^{2/3}$ and $C_{D_1}\varepsilon^{2/3}$. The phase changes no value under this rescaling. Write $k/R=\sqrt w\,U$, $k_s/R^2=w v$, $p=Y\cdot N=v\eta+u\zeta$. With dots now for $\tau$ derivatives, the equations are
$$
 \dot Y=T=ue-vJe,\quad \dot W_o=-pN,\quad \dot w=-pv,
 \quad \dot e=-(pu/w)Je,\qquad
 \dot\phi=\sqrt w/\varepsilon+Up/(2w).                                \tag{13}
$$
We show that uniformly through a fixed neighborhood of $\tau=1/\gamma$,
$$
 \begin{aligned}
    Y&=(1-\gamma\tau)e_R+o(1),\\
    W_o&=-w_0(\tau)e_R+o(1),\qquad
                  w_0(\tau)=(2\tau-\gamma\tau^2)/3 .
 \end{aligned}                                                        \tag{14}
$$
The limits of these two fields are uniform from $\tau=0$ up to any fixed $\tau_b<2/\gamma$. On compact positive subintervals we will also have
$$
       \psi=\beta_R+\pi+o(1),\qquad
       \phi/R^2=\int_0^\tau\sqrt{w_0(t)}\,dt+o(1).                      \tag{15}
$$

### Leaving small stress

We give details since fixed-interval averaging away from zero is insufficient at $\tau=0$. Use $I=\sqrt w\,\zeta$, the polynomial $\Psi$ of (11) now with the actual $\eta,\zeta$, and put
$$
      P_1=\Psi-wU,\qquad Q_1=-Uv\eta/3-U^3\zeta/6,\qquad
      I_c=I-\varepsilon P_1/w,\qquad w_c=w-\varepsilon Q_1/\sqrt w .
$$
Directly from (13), or [RealIncomingLayer.md](../ReflectedScattering/RealIncomingLayer.md), on $0<w\le1$, $|Y|\le2$,
$$
 |\dot I_c|\le C\varepsilon/w^2,\qquad
 |\dot w_c+2\eta/3|\le C\varepsilon/w^{3/2},\qquad
 |w_c/w-1|\le C\varepsilon/w^{3/2}.                                    \tag{16}
$$
Indeed $\sqrt w\,\dot I=p(u\eta-v\zeta)-wv+\zeta pv/2=(P_1)_\phi$, and $(Q_1)_\phi=\dot w+2\eta/3$. The remaining derivatives of $\eta,\zeta$ are $O(1/w)$.

Take $H$ sufficiently large and $\eta_0$ sufficiently small in (12), then fix $D_1$ and let $R$ grow. Denote $w(\tau_1)$ by $w_1$. We have $\eta(\tau_1)<-3/4$, $|\zeta(\tau_1)|\le 2\eta_0$. In a small fixed interval $[\tau_1,\tau_a]$ we can ensure $3/4\le|Y|\le 5/4$ and $w\le1$ by (13). As long as $\eta<-1/2$ and $w\ge w_1/2$, (16) gives
$$
          \dot w_c\ge 1/4,\qquad 0.9w\le w_c\le1.1w,
          \qquad w\ge c_0(w_1+\tau-\tau_1)
$$
with in particular $w\ge(0.9/1.1)w_1$. Integrating the first bound of (16) gives
$$
         |I|\le 2\eta_0\sqrt{w_1}+C\varepsilon/w_1,
 \qquad |\zeta|\le C(\eta_0+H^{-3/2}) .
$$
This excludes the first loss of $\eta<-1/2$ by $\eta^2+\zeta^2=|Y|^2$, and proves the estimates throughout the interval. We also have $I=O_{D_1}(\varepsilon^{1/3})$. The direction of $e$ stays near $-e_R$ there by these estimates and $|\dot Y|=1$, taking $\tau_a$ small. In particular it keeps the lift selected in (12).

### Averaging and phase

Along a subsequence with $e_R\to E$, the uniformly Lipschitz fields $Y,W_o$ have limits on bounded time intervals. Their initial data at $\tau=0$ tend to $E,0$. On compact intervals of positive limiting stress, (13) gives the averaged equations
$$
          \dot Y=\gamma e,\qquad
          \dot W_o=-(I_{\rm mat}+e\otimes e)Y/3 ,                      \tag{17}
$$
where $I_{\rm mat}$ is the identity matrix. Indeed the phase means of $v,uv$ vanish, $\overline{v^2}=2/3$, $\overline{u^2}=1/3$. For the error integrate a periodic phase primitive of the zero-mean part divided by $\sqrt w$, using the last equation of (13) and bounded slow derivatives. The integral error is $O(\varepsilon)$ on such a compact interval.

The preceding lower bound for $w$ gives positive limiting stress for $0<\tau\le\tau_a$, and $I\to0$ there implies $e=-Y/|Y|$ in the limit. Equations (17) therefore give (14) on that interval. Uniqueness of (17) in the region $|W_o|>0$ continues the same limit to every $\tau_b<2/\gamma$. This proves uniform convergence in (14) by subsequence extraction. The continuous real lift of the direction on positive compact subintervals then gives the first statement of (15).

Choose the phase at $s=R$ on the branch with $U>0$, $v>0$, available by (8), and continue it as a real variable. The inner part up to $D_1$ has bounded phase change by (9) and its positive lower stress bound. In (13) the phase is strictly increasing from $\tau_1$ onward on the required interval, by (16) and (14) with $H$ large. Also $\int_{\tau_1}^{\tau_b}\varepsilon/w\,d\tau=O(\varepsilon|\log\varepsilon|)$ by the lower bound near zero and (14) elsewhere. Multiplying the phase equation by $\varepsilon$ gives the second part of (15).

## 4. The second reflection and the inflection count

Fix $0<\tau_-<1/\gamma<\tau_+<2/\gamma$. Denote the increasing integral in (15) by $B(\tau)$. Choose $0<r_-<r_+$ so that
$$
                   r_-^2 B(\tau_+)<P< r_+^2 B(\tau_-).
$$
For each large integer $j$, take the parameter box
$$
       -\lambda\le c\le\lambda,\qquad
       r_-\sqrt j\le R\le r_+\sqrt j,\qquad
       \tau_-\le\tau\le\tau_+ .
$$
At the physical endpoint $s=R(1+\tau)$ consider the continuous functions
$$
                \psi-\pi,\qquad \phi-jP,\qquad \eta .
$$
Their signs are respectively negative and positive on the two corresponding faces. For the first this follows from (8), (15) and the choice of $\lambda$. For the second it follows from (15) and the choices of $r_\pm$. For the third it follows from $\eta=\gamma\tau-1+o(1)$ by (14). Continuity in all parameters follows from the construction of the radial arc, ordinary differential equation dependence and the specified phase and angle lifts. Thus they have a common zero. For example subtract the vector of these functions from the parameter vector and project coordinatewise onto the box. Brouwer's fixed point theorem gives a fixed point, which cannot be on a face by the strict signs and therefore solves the three equations.

At a common zero $U=\sqrt2$, $v=0$, hence $k_s=0$, $T=e$, $\theta=\psi=\pi$ and $G=R\eta=0$. These data and the initial data both satisfy $k_s=G=0$. Write $s_*$ for the chosen endpoint. System (2) is reversible under $(k,v_0,F,G)\mapsto(k,-v_0,F,-G)$ and reversal of arclength. Consequently reflection at $s_*$ returns the support to its initial state at $2s_*$. The total signed angle is $2\pi$, so the frame and $X=GT-FN$ also return. This gives a smooth closed immersion of turning number one. A shorter period would divide the turning number by an integer greater than one, so the period is primitive.

Let the parameters vary through the resulting sequence. The terminal $\tau$ tends to $1/\gamma$ by (14), and $\beta_R\to0$ by (15). The first part of the path goes from near the center to near $R(1,0)$ and then back to near the center in the scaled limit, by (8) and (14). The second part is the reflection of this path in the vertical axis, with arclength reversed, since both endpoints have $G=0$ and horizontal tangents. These formulas prove the stated limiting path after a cyclic change of starting point. In the limit the maximum stress amplitude in units $R^2$ is $w_0(1/\gamma)=1/(3\gamma)$. Hence $A/R\to1/\sqrt{3\gamma}$ and the length limit in (1) follows.

To count zeros on the radial part, differentiate (2) to get
$$
                      k_{sss}=Gk-\tfrac32 k^2 k_s .
$$
In the variable $t$ of (3), the same function $k$ satisfies a homogeneous linear third order equation with coefficients uniformly bounded in $R$. Indeed $d/ds=\rho\, d/dt$, $\dot\rho/\rho=\delta/3$, and $G/\rho^3,k^2/\rho^2,\delta,\dot\delta$ are bounded by (3), (6). Any nonzero solution of such an equation has at most two distinct zeros in an interval of sufficiently small fixed length $l$. Otherwise the function and its first two derivatives each vanish somewhere there by Rolle's theorem. Thus each of their suprema is bounded by $l$ times the supremum of the next derivative. The equation then forces all three to vanish if $l$ is small enough. This bounds the number of radial zeros by $O(1+D)=O(R^{4/3})$. The same argument in the inner coordinate $x$ on $[0,D_1]$ gives $O_{D_1}(1)$ zeros there by (9).

On the remaining arc to $s_*$ the increasing phase gives $2j+O(1)$ simple zeros, since its initial value is bounded and its terminal value is $jP$. Thus after reflection,
$$
 N_0=4j+O(R^{4/3}),\qquad
 \frac{jP}{R^2}\longrightarrow B(1/\gamma)
                 =\frac{\pi}{4\gamma\sqrt{3\gamma}} .
$$
Multiplication by $R^2/A^2\to3\gamma$ gives (1), using $P^2\gamma=8\pi$ from [the oscillator quadrature](ShortPeriodClassification.md). The number of inflections tends to infinity on these primitive immersions and is unchanged by similarities and reparametrization. This proves infinitude of the similarity classes.
