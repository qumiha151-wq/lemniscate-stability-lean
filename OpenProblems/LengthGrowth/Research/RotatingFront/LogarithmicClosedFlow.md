# A closed free elastic flow with logarithmic excess over fourth-root length growth

We use the rotating profile constructed in [RotatingFront.md](RotatingFront.md). Its existence is the only computer-assisted input. The argument below matches it to a second reflection axis by solving the curvature evolution on an expanding interval. The initial curvature is allowed to vary. This freedom permits a time boundary condition for unstable modes and an independent scalar closure condition.

**Theorem.** Let $U,p,F_*,G_*$ be the profile of Section 1 of [RotatingFront.md](RotatingFront.md), with $\omega>0$ as there. There exists a smooth forward free elastic flow of closed plane immersions of turning number zero such that
$$
       \lim_{t\to\infty}\frac{L_{\rm ph}(t)}{t^{1/4}\log t}
                    = 2\,2^{1/4}\omega >0.                           \tag{1}
$$
Here the physical energy is $\tfrac12\int k^2\,ds$ and the physical normal velocity is $-(k_{ss}+k^3/2)$ in the left normal. Self-intersections are allowed.

The analytic implication works whenever the profile has the stated endpoint symmetries and exponential limits, with $0<\omega<1/8$. In particular it does not require a numerical spectral stability test for that profile.

## 1. The quarter arc

Use normalized time $\tau=\tfrac12\log(1+2t)$ and length scale $(1+2t)^{1/4}$. A normalized arclength coordinate $s$ based at the origin is used on a quarter arc $0\le s\le l(\tau)$. With $N=iT$ the target equation for position at fixed $s$ is
$$
   X_\tau=-FN+GT-X/2,\qquad F=k_{ss}+k^3/2,\qquad
   G_s=1/2-kF,\qquad G(0)=0.
$$
This choice gives $T_\tau=(-F_s+kG)N$ at fixed $s$, hence the system for curvature and length is
$$
 \begin{split}
  k_\tau&=\mathcal B(k)=-k_{ssss}-\tfrac52 k^2k_{ss}-3kk_s^2
                   -\tfrac12k^5+\tfrac12 k+G[k]k_s,\\
  G[k](s)&=-kk_s(s)+\int_0^s\big(k_s^2+(1-k^4)/2\big)\,dr,\\
  l'&=-G[k](l).
 \end{split}                                                        \tag{2}
$$
In the formula for $G$, the first term means $-k(s)k_s(s)$. The boundary conditions are
$$
       k(0)=k_{ss}(0)=0,\qquad k_s(l)=k_{sss}(l)=0.                     \tag{3}
$$
They prescribe odd reflection at the first end and even reflection at the second. To close the curve we also need
$$
                          X(l)\cdot T(l)=0.                          \tag{4}
$$
We impose (4) at the initial time. Its propagation and smooth geometric reconstruction are proved in Section 8.

The half-line profile solves $\mathcal B(U)=0$, since $F_*'=UG_*+\omega$ and $G_*'=1/2-UF_*$. There is $\nu>0$ with
$$
 |U-1|+|G_*+\omega|+\sum_{j=1}^m|\partial_s^j U|
              \le C_m e^{-\nu s}\qquad(s\ge0)                         \tag{5}
$$
for each fixed $m$, by the profile equations and exponential convergence. Both $U(0),U''(0)$ vanish. In particular a long quarter arc ending in the circular part should have $l'$ close to $+\omega$.

## 2. Right inverse at the first end

We give the operator argument to handle any unstable directions of the profile. On $L^2(0,\infty)$ put
$$
   D_0=\{v\in H^4(0,\infty): v(0)=v''(0)=0\},\qquad
   A=D\mathcal B(U)\quad\text{on }D_0 .
$$
For any smooth base $K$ with $K(0)=0$, the variation of $G$ on perturbations vanishing at zero is
$$
 \mathcal G_K v=-Kv'+K'v-2\int_0^s(K''+K^3)v\,dr .                    \tag{6}
$$
Let $A_0=-\partial_s^4-(5/2)\partial_s^2-2$ and $A_\infty=A_0-\omega\partial_s$, both on $D_0$. The difference $A-A_\infty$ maps $H^2\cap D_0$ boundedly in the $H^2$ norm into $L^2$, and is compact from $D_0$ with its $H^4$ norm into $L^2$. Indeed its local terms have at most two derivatives and exponentially decreasing coefficients, by (5). For the nonlocal part of (6) the kernel
$-2U'(s)(U''(r)+U(r)^3)\mathbf1_{0<r<s}$ is square integrable since $\int s|U'(s)|^2\,ds<\infty$. This uses the decay of $U'$ multiplying the variation of $G$. The function $G_*$ itself tends to the nonzero constant $-\omega$, which accounts for the first derivative in $A_\infty$.

On $\operatorname{Re}\lambda>-1/4$, the odd extension and Fourier transformation give
$$
 \|\partial_s(\lambda-A_0)^{-1}\|
 \le\sup_{\xi\ge0}\frac{\xi}{(\xi^2-5/4)^2+3/16}\le8.
$$
Use the constant $3/16$ for $\xi\le3/2$, and the increasing denominator divided by $\xi$ thereafter. Since $8\omega<1$, a Neumann series gives $(\lambda-A_\infty)^{-1}$ on this half-plane. On $\operatorname{Re}\lambda\ge-1/8$, for $j=0,2,4$,
$$
       \|(\lambda-A_\infty)^{-1}\|_{L^2\to H^j}
               \le C(1+|\lambda|)^{j/4-1}.                           \tag{7}
$$
The Fourier multiplier for $A_0$ satisfies these estimates because
$|\lambda+\xi^4-(5/2)\xi^2+2|\ge c(1+|\lambda|+\xi^4)$ there. The bounded Neumann factor acts on the input in $L^2$.

The operator $C(\lambda)=(A-A_\infty)(\lambda-A_\infty)^{-1}$ is compact and analytic. It has small norm for large $|\lambda|$ in (7) by the $H^2$ estimate. The analytic Fredholm alternative therefore leaves only finitely many exceptional points in $\operatorname{Re}\lambda\ge-1/8$. Equivalently, locally one may approximate $C(\lambda_*)$ by a finite-rank operator $K$, invert $I-C(\lambda)+K$ in a neighbourhood, and decide the remaining invertibility by a finite determinant on $\operatorname{ran}K$. The identically singular alternative is excluded by invertibility at large positive $\lambda$ and connectedness. Thus for arbitrarily small $\eta>0$ the line $\operatorname{Re}\lambda=-\eta$ avoids the spectrum of $A$, and the bounds (7) hold there with $A$ in place of $A_\infty$.

We will choose such an $\eta$ small enough relative to the truncation rate in Section 3. Given $f$ on $\tau\ge0$ with $e^{\eta\tau}f\in L^2_{\tau,s}$, extend the weighted forcing by zero to all real time. Apply the Fourier multiplier
$$
                 (i\zeta-\eta-A)^{-1}
$$
in the time variable, undo the weight and restrict to $\tau\ge0$. By (7) and Plancherel this gives a real bounded right inverse for $\partial_\tau-A$ with
$$
   \|e^{\eta\tau}u_\tau\|_{L^2}+\|e^{\eta\tau}u\|_{L^2_\tau H^4_s}
                  \le C_\eta\|e^{\eta\tau}f\|_{L^2}.                  \tag{8}
$$
Only the forcing is extended by zero. The solution can have a nonzero initial trace. In particular any unstable modes are fixed by the weighted condition toward the future.

## 3. A reference interval and a stationary truncation

Fix a large $L_0$ and set
$$
 L(\tau)=L_0+\omega\tau,\qquad D_L=\{(\tau,x):\tau>0,\ 0<x<L(\tau)\}.
$$
Choose a smooth cutoff $\chi$ equal to one on $[0,1/10]$ and zero on $[1/5,1]$. Set
$$
          K(x,\tau)=1+\chi(x/L)(U(x)-1),\qquad A_L=D\mathcal B(K)
$$
using $x$ as arclength for now, with $G[K]$ integrated from zero. Then $K$ satisfies (3) on the reference interval. There is $\sigma>0$ independent of $L_0$ such that
$$
 \begin{split}
 &\|\mathcal B(K)-K_\tau\|_{L^2(0,L)}
       +|G[K](L)+\omega| \le C e^{-\sigma L},\\
 &\| (A_L-A)v\|_{L^2(0,L)}\le C e^{-\sigma L}\|v\|_{H^2(0,L)},\\
 & A_L v=A_0v+G[K](L)v_x\qquad (x\ge L/5).
 \end{split}                                                         \tag{9}
$$
In the second line $A$ acts by the half-line expression on the restriction, which only uses values to the left of the point. To check these estimates, below $L/10$ there is no truncation. Above $L/10$ the errors in $K-U$ and four spatial derivatives and in $K_\tau$ are $O(e^{-\nu L/10})$. Formula (2) gives at worst an extra factor $C(1+L)$ for the difference of the $G$'s. The integral in (6) costs at most $C\sqrt L\|v\|_{L^2}$ and is multiplied by $K'$ or $U'$. All polynomial factors can be absorbed by decreasing $\sigma$. On the constant part of $K$, the variation (6) disappears from $A_L$ because $K'=0$. We use a fixed $\sigma<\nu/10$ small enough for (9) and the geometric truncation in Section 5. Now fix $\eta$ from Section 2 with $0<\eta<\min(1/8,\sigma\omega/2)$.

On $D_L$ let $Y$ have norm $\|f\|_Y=\|e^{\eta\tau}f\|_{L^2}$, and let $X$ be the space with the homogeneous traces (3) in $x$ and norm
$$
                \|u\|_X=\|u_\tau\|_Y+\sum_{j=0}^4\|\partial_x^j u\|_Y .
$$
The time derivative is at fixed $x$. These are Banach spaces. Uniformly in $L_0\ge1$,
$$
       \sup_{\tau\ge0}e^{\eta\tau}\|u(\tau)\|_{H^2(0,L(\tau))}
                       \le C\|u\|_X .                               \tag{10}
$$
Indeed split by a smooth partition of unity in $x/L$ into two pieces vanishing near the opposite ends. Extend the left piece by zero beyond its support in $x$ and the right one in the coordinate $y=L-x$. The time derivative in the latter chart adds $\omega\partial_x$, and all cutoff derivatives are uniformly bounded. Odd extension at the left end and even extension at the right end preserve $H^4$ by (3). On the fixed line the trace bound and continuity into $H^2$ follow by differentiating the squared $H^2$ norm, bounding its derivative by $2\|u\|_{H^4}\|u_\tau\|_2$ in Fourier norms and using density. This also gives local time continuity into $H^2$ in the two charts. In what follows $C$ may depend on the fixed profile, cutoffs and $\eta$, but is independent of $L_0$ sufficiently large.

## 4. A right inverse on the moving interval

Write $\mathcal L=\partial_\tau-A_L$. There is a bounded right inverse
$$
                 R_L:Y\longrightarrow X,\qquad \|R_L\|\le C.         \tag{11}
$$

To prove it split the forcing by smooth functions of $x/L$ adding to one, the left forcing supported where $x/L\le 11/20$ and the right where $x/L\ge9/20$. Extend the left forcing by zero onto the positive $x$ half-line, and solve using (8). For the right forcing use the half-line $y=L-x$, extend by zero and solve
$$
                       v_\tau=A_0v+f_{\rm right},\qquad v(0)=0
$$
where the initial condition is at time zero, and impose $v_y=v_{yyy}=0$ at $y=0$. The even extension gives the estimate (8) by the Fourier multiplier of $A_0$, since $\xi^4-(5/2)\xi^2+2\ge7/16$. In particular the forward solution is the convolution with the decaying semigroup and has zero initial trace.

Multiply the left solution by a cutoff equal to one for $x/L\le 11/20$ and zero for $x/L\ge 3/4$. Multiply $v(\tau,L-x)$ by a cutoff equal to one for $x/L\ge9/20$ and zero for $x/L\le1/4$. The sum defines $R_0 f$ with $\|R_0 f\|_X\le C\|f\|_Y$. All spatial and time derivatives of the cutoffs of positive order that occur are $O(1/L_0)$. For the left piece use (9) and commute the cutoff with $A_L$. The nonlocal commutator is exactly zero, since wherever $K'\ne0$ the cutoff equals one throughout the integration interval in (6). For the right piece the nonlocal term is zero by the same support property. On its support $G[K](L)=-\omega+O(e^{-\sigma L})$. The change of coordinate contributes $+\omega v_y$ to $\partial_\tau$ at fixed $x$, matching the drift $-\omega\partial_x$. Consequently
$$
                    \|\mathcal L R_0-I\|_{Y\to Y}\le C/L_0 .
$$
For $L_0$ large, $R_L=R_0(\mathcal L R_0)^{-1}$ proves (11).

## 5. One scalar for geometric closure

For a curvature $H$ on $[0,L_0]$ define $\theta(x)=\int_0^x H,\ T_H=(\cos\theta,\sin\theta),\ X_H(x)=\int_0^xT_H$, and
$$
       Q(H)=X_H(L_0)\cdot T_H(L_0)
                =\int_0^{L_0}\cos(\theta(x)-\theta(L_0))\,dx .
$$
Write $K_0=K(\cdot,0)$. Truncation gives
$$
      |Q(K_0)|\le C e^{-\sigma L_0},\qquad
      \sup_{x\le L_0}|X_{K_0}(x)|\le C .                              \tag{12}
$$
In fact the front has $X_U+N_U=O(e^{-\nu x})$ and the angle and position errors of the truncation are bounded by $C(1+L_0)^2 e^{-\nu L_0/10}$. In particular on the terminal circular arc $X_{K_0}=C_0-N_{K_0}$ with $|C_0|\le C e^{-\sigma L_0}$.

Denote the first variation by $\alpha$. Differentiating the integral and exchanging the order of integration gives
$$
        \alpha v=\int_0^{L_0}\big(X_{K_0}(x)\cdot N_{K_0}(L_0)\big)v(x)\,dx .
$$
Thus $|\alpha v|\le C\sqrt{L_0}\|v\|_2$. The remainder
$R_Q(v)=Q(K_0+v)-Q(K_0)-\alpha v$ satisfies
$$
     |R_Q(v)-R_Q(w)|\le C L_0^2(\|v\|_2+\|w\|_2)\|v-w\|_2              \tag{13}
$$
by the bounded second derivative of cosine and Cauchy–Schwarz.

We construct a homogeneous solution for the extra scalar. Fix a smooth nonnegative even function $\psi(y)$ supported on $|y|\le1/2$ with $\int_0^\infty\psi=1$. On the right half-line of Section 4 take the forward homogeneous $A_0$ solution with this initial value. Its norm in (8) is bounded independently of $L_0$ by the Fourier formula. Use the same right cutoff and change of coordinate to obtain $v_b\in X$. Then $\|\mathcal L v_b\|_Y\le C/L_0$, while
$$
       \alpha v_b(0)=-\int_0^{1/2}\psi(y)\cos y\,dy+O(e^{-\sigma L_0})
$$
by the terminal circle description. Set $v_*=v_b-R_L\mathcal L v_b$. By (10), (11) the change in the scalar is $O(1/\sqrt{L_0})$. Thus $\mathcal L v_*=0$, $\|v_*\|_X\le C$, and $|\alpha v_*(0)|\ge1/2$. We have obtained a linear solution operator to
$$
              \mathcal L u=f,\qquad \alpha u(0)=h,\qquad
              \|u\|_X\le C(\sqrt{L_0}\|f\|_Y+|h|)                     \tag{14}
$$
by adding $(h-\alpha (R_L f)(0))v_*/(\alpha v_*(0))$ to $R_L f$.

## 6. The actual arclength coordinate

We seek $l=L+a$ with $a(0)=0$. Use a smooth function $\rho$ of $x/L$ equal to zero for $x/L\le1/4$ and one for $x/L\ge3/4$. Define
$$
        s=x+a(\tau)\rho,\qquad J_s=1+a\rho_x,\qquad
        D=J_s^{-1}\partial_x,\qquad k(s,\tau)=K(x,\tau)+u(x,\tau).
$$
The symbol $J_s$ here denotes the Jacobian $\partial s/\partial x$. All $\rho$ derivatives below are taken at fixed $x$ or fixed $\tau$ as appropriate. Give $a$ the norm
$$
         \|a\|_Z=\|e^{\eta\tau/2}a'\|_{L^2_\tau},\qquad a(0)=0.
$$
The locally absolutely continuous functions with finite norm form a Banach space and $\sup|a|\le C_\eta\|a\|_Z$. For $\|a\|_Z\le1$ and $L_0$ large the coordinate is increasing with $1/2\le J_s\le2$, and is a translation or the identity near either boundary. The traces (3) are therefore unchanged.

With $H=K+u$, the exact primitive in the new coordinate is
$$
   G_a(H)=-H D H+\int_0^x
               \big(H_x^2/J_s+(1-H^4)J_s/2\big)\,dr.                   \tag{15}
$$
Inside the integral the spatial functions are evaluated at $r$. Write $\mathcal B_a$ for (2) with derivatives $D$ and primitive (15). The system becomes
$$
 \begin{aligned}
 \mathcal L u&=f_0+\mathcal N_1(u,a),&
   f_0&=\mathcal B(K)-K_\tau,\\
 a'-\Gamma u&=w_0+\mathcal N_2(u,a),&
   w_0&=-G[K](L)-\omega,\\
 \alpha u(0)&=-Q(K_0)-R_Q(u(0)),&
   \Gamma u&=-(\mathcal G_K u)(L),
 \end{aligned}                                                       \tag{16}
$$
where
$$
 \begin{split}
  \mathcal N_1&=\mathcal B_a(K+u)-\mathcal B(K)-A_L u
                         +(a'\rho+a\rho_\tau)D(K+u),\\
  \mathcal N_2&=-\big(G_a(K+u)-G[K]-\mathcal G_K u\big)(L).
 \end{split}
$$
In particular there is no term linear in $a$ in either equation. Wherever the coordinate varies, $K=1$, the derivatives of $K$ vanish and the integrand in (15) at $K=1$ is zero. Thus $G_a(K)=G[K]$ identically. The scalar condition at time zero has no coordinate correction because $a(0)=0$.

Let $Y_2$ have norm $\|e^{\eta\tau/2}w\|_{L^2_\tau}$. Equation (6) and the end traces give $|\Gamma u|\le C\sqrt L\|u\|_{L^2(0,L)}$, so
$$
              \|\Gamma u\|_{Y_2}\le C\sqrt{L_0}\|u\|_X.
$$
Here and below $\sup_{\tau\ge0}L(\tau)^j e^{-\eta\tau/2}\le C_j L_0^j$ for $L_0\ge1,\ j\ge0$. The linear left side of (16) has a right inverse from $Y\times Y_2\times\mathbb R$ to $X\times Z$ of norm at most $C L_0$. Indeed first use (14), then integrate $a'=w+\Gamma u$ from zero.

## 7. Nonlinear estimates and existence

We provide the estimates on the whole time half-line. Write $M=\|u\|_X+\|a\|_Z\le1$ and $m(\tau)=\|u(\tau)\|_{H^2}\le CM e^{-\eta\tau}$ by (10). The bounds of $u,u_x$ in the supremum norm are at most $C m(\tau)$, with constants uniform on the intervals of length at least one. From (15), (6),
$$
 \begin{split}
 \|\mathcal G_K u\|_\infty &\le C\sqrt L\,m,\\
 \|R_G\|_\infty :=
 \|G_a(K+u)-G[K]-\mathcal G_K u\|_\infty
                          &\le C(m^2+|a|m),\\
 \|R_G\|_{L^\infty(0,L/4)}&\le C m^2.                                 \end{split} \tag{17}
$$
Indeed the unmodified primitive has remainder bounded by $C m^2$ from the local product and the integrals of $u_x^2,u^2$ times bounded functions. In the changed region only $u$ and its derivatives depart from the constant base. The changes in both $J_s$ and $1/J_s$ are $O(|a|/L)$, and $\int |u|\le\sqrt L\,m$. This gives the middle estimate. The primitive integrates from the left, so the coordinate change contributes nothing on the first quarter. In particular $\|\mathcal N_2\|_{Y_2}\le C M^2$ even though $a$ itself need not decay.

For the first equation we detail the sources of the bound
$$
                 \|\mathcal N_1\|_Y\le C\sqrt{L_0}\,M^2.              \tag{18}
$$

* For the local differential terms at $a=0$, the fourth derivative cancels exactly. The remaining nonlinear Taylor remainders are bounded in spatial $L^2$ by $C m^2$, by the $H^2$ control and the uniform bounds on $K$ and its derivatives. For $a\ne0$, each difference $D^j-\partial_x^j$, $1\le j\le4$, has coefficients bounded by $C|a|/L$, supported where $K=1$. This costs at most $C|a|\|u\|_{H^4}$ in spatial $L^2$, hence $C M^2$ in $Y$.
* For the primitive times the curvature derivative, the residual at the unchanged derivative is $R_G K_x+(\mathcal G_K u+R_G)u_x$. Here $\|K_x\|_2\le C$, its support lies before $L/4$, and (17) applies. Thus the spatial cost is at most $C\sqrt L\,m^2$. The changed derivative adds at most $C(1+\sqrt L\,m)|a|m/L$, by the uniform bound on $G[K]$. For the term $|a|m/L$ use the weighted $L^2_\tau H^2_x$ part of $X$, since $a$ need not decay. For $\sqrt L\,m^2$ use (10) on one factor.
* In the time-coordinate correction the derivative of $K$ vanishes wherever its multiplier is nonzero. The spatial cost is at most $C(|a'|+|a|/L)m$. For the first term use $\|a'\|_{L^2_\tau}\sup e^{\eta\tau}m$, and for the second use $\|e^{\eta\tau}m\|_{L^2_\tau}\sup |a|$.

The corresponding difference estimates for two pairs are
$$
 \|\Delta\mathcal N_1\|_Y+\|\Delta\mathcal N_2\|_{Y_2}
 \le C\sqrt{L_0}(M_1+M_2)(\|\Delta u\|_X+\|\Delta a\|_Z).
$$
Indeed in (17) the quadratic terms give $C(m_1+m_2)\|\Delta u\|_{H^2}$, and the mixed terms give $C(|\Delta a|m_1+|a_2|\|\Delta u\|_{H^2})$. In (18) expand differences of products one factor at a time using the same bounds. Changes in coefficients of $D^j-\partial_x^j$ cost $C|\Delta a|/L$ by $J_s\ge1/2$. These estimates use at most one $H^4$ factor or one $a'$ factor in any product. Together with (13), the full nonlinear data in (16) have Lipschitz bound $C L_0^2(M_1+M_2)$ relative to the $X\times Z$ norm, and vanish at zero.

Equations (9), (12) and $\eta<\sigma\omega/2$ give
$$
                   \|f_0\|_Y+\|w_0\|_{Y_2}+|Q(K_0)|
                          \le C e^{-\sigma L_0}.
$$
Compose the right side of (16) with the bounded linear right inverse of Section 6. On the closed ball of radius $e^{-\sigma L_0/2}$ in $X\times Z$ the resulting map is a contraction into that ball for large $L_0$, since the polynomial losses are dominated by the exponential. Its fixed point solves the exact equations (16). In particular
$$
                         l(\tau)=L_0+\omega\tau+O(1)                 \tag{19}
$$
for the whole trajectory.

## 8. Regularity, closure and the physical flow

First the solution is smooth at positive times. On a compact time interval put $z=s/l$ and $V(z,\tau)=k(lz,\tau)$. By the coordinate change, (10) and the time norm we have $V\in C_\tau H^2_z\cap L^2_\tau H^4_z$, $\partial_\tau V\in L^2_\tau L^2_z$. The change of variable for the time derivative uses a bounded spatial derivative and a locally square-integrable coordinate velocity. These statements also follow by approximating in the two charts of (10). The derivative $l'=-G[k](l)$ is continuous by (2) and $H^2$ continuity. Extend $V$ oddly at $0$ and evenly at $1$ to a $4$-periodic function. The boundary conditions (3) give an $H^4$ extension at almost every time. Its equation is
$$
 V_\tau+l^{-4}V_{zzzz}
  =-l^{-2}\big(\tfrac52 V^2 V_{zz}+3VV_z^2\big)
      -V^5/2+V/2+l^{-1}B V_z,\qquad
 B=G[k](lz)-zG[k](l).
$$
The function $B$ vanishes at both ends and extends oddly about both. Its derivative is $l(1/2-V(l^{-2}V_{zz}+V^3/2))-G[k](l)$, even at both ends, with integral zero on $[0,1]$. Thus the extended equation holds on the periodic line. For integer $m\ge2$, continuity of $V$ into $H^m$ gives continuity of $B$ into $H^{m-1}$ and of the whole right side into $H^{m-2}$, by the one-dimensional product estimates. Use time variable $\int_0^\tau l(r)^{-4}\,dr$ on a compact interval. In the resulting Duhamel formula the periodic fourth-order heat multiplier gains three derivatives with norm at most $C(1+t^{-3/4})$, integrable near zero. Consequently $V$ is continuous into $H^{m+1}$ away from the initial time. Iteration gives all spatial derivatives. The equation and the length equation then give smoothness in time as well.

Reconstruct the angle by $\theta_s=k$ and $\partial_\tau\theta(0)=-F_s(0)$ for positive times, with any choice of additive constant at one positive time. Put $T=(\cos\theta,\sin\theta)$ and $X(s)=\int_0^s T$. Equation (2) gives $\theta_\tau=-F_s+kG$ at fixed $s$. Differentiating $-FN+GT-X/2$ in $s$ now gives exactly $T_\tau$, and this expression vanishes at zero by (3) and $G(0)=0$. Hence the target normalized position equation holds. Along the moving endpoint
$$
    \frac d{d\tau}\theta(l,\tau)=-F_s(l)+k(l)(G(l)+l')=0,\qquad
    \frac d{d\tau}X(l,\tau)=-F(l)N(l)-X(l)/2 .
$$
Thus $q=X(l)\cdot T(l)$ satisfies $q'=-q/2$. It is independent of the additive angle and extends continuously to time zero by the curvature trace. Equation (16) gives $q(0)=0$, proving (4). In particular the line through zero normal to $T(l)$ is fixed in time.

Reflect the arc backwards about this fixed line to obtain $[0,2l]$, then use $X(2l+s)=-X(2l-s)$ to obtain a closed curve of period $4l$. The even curvature reflection at $l$ and odd curvature reflection at the centers imply smoothness of all joins by the periodic regularity above. Indeed the first reflection reverses both the plane orientation and the curve parameter, leaving curvature unchanged, while the second has only the parameter reversal. The resulting turning number is zero. With the fixed parameter $s/l$ the change of coordinate adds only a tangential velocity. All reflecting isometries are fixed, so on the whole closed immersion the normalized normal velocity is $-F-X\cdot N/2$, with the correct change of sign of the signed quantities on reversing orientation.

Finally multiply the normalized position by $(1+2t)^{1/4}$ at $\tau=\tfrac12\log(1+2t)$. The normalization term cancels and $\tau_t=(1+2t)^{-1}$ gives the physical normal speed $-F_{\rm ph}$. A smooth reparametrization removes the tangential part on each compact interval of positive time, by the ordinary differential equation for a time-dependent vector field on the parameter circle. Start the flow at any positive physical time and translate time to obtain smooth initial data. Before translation its length is
$$
            L_{\rm ph}(t)=4(1+2t)^{1/4}\left(L_0+
                      \tfrac{\omega}{2}\log(1+2t)+O(1)\right).
$$
The translation preserves (1). This proves the theorem.

## Appendix. Exactly six simple inflections

The [Lean theorem](../../LengthGrowth/Inflections/SixInflections.lean) now proves this assertion. Its [proof](../SixFlow/README.zh.md) uses one monotone derivative weight in place of the individual step tests below.

The same flow has exactly six simple curvature zeros on each sufficiently late closed slice. Thus a uniform finite bound on the number of inflections is compatible with the logarithmic factor in (1).

Here are details of the additional integer tests in [check_front.py](check_front.py), with the notation of [RotatingFront.md](RotatingFront.md). Before step $j$, indexed from $0$ through $895$, the nominal node satisfies
$$
                   |(y_j)_1|\ge 1/2\quad\text{or}\quad |(y_j)_2|\ge6/5.
$$
After that step, $(y_{j+1})_1<-1/20$ for $j<20$, and $(y_{j+1})_1>1/20$ for $j\ge20$. The exact nodes are within $10^{-13}$ of the nominal nodes. Along a step, (4) and the trial path estimate in Section 3 of the profile proof give $|k|\le2.401,\ |p|\le3.001,\ |F|\le2.001$. Equation (1) of that proof gives variations of $k,p$ from their values at the beginning of the step bounded respectively by
$$
             3.001/8<0.376,\qquad (2.001+2.401^3/2)/8<1.116 .
$$
Consequently every step has either $|k|>0.12$ throughout or $|p|>0.08$ throughout. In the latter case $k$ is strictly monotone. The profile therefore has the simple zero at the center and exactly one further simple zero on the positive half-line, in the open step $j=20$. There are no zeros past $s=112$ by the bound on the circular tail.

By (5), (10), and the uniform one-dimensional $H^2$ to $C^1$ estimate, the reference-coordinate curvature $K+u$ differs from $U$ in $C^1(0,L(\tau))$ by a quantity tending to zero. The endpoint at zero is fixed by (3). The two simple zeros therefore persist without additional zeros for all sufficiently large $\tau$, since the profile stays uniformly positive on the far end. The arclength coordinate change is increasing. Reflection supplies four interior zeros from the one noncentral zero, and two center zeros on the closed period, giving six in total. Taking the physical time translation sufficiently late gives this count from the initial time onward.
