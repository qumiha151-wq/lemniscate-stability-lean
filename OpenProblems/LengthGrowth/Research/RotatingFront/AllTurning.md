# Logarithmic length growth in every turning class

This note extends [LogarithmicClosedFlow.md](LogarithmicClosedFlow.md) to prescribed turning number. We use its normalized time, arclength convention, linear estimates and weighted spaces. The only numerical input is the same profile $U$ from [RotatingFront.md](RotatingFront.md), including the simple-zero tests in the appendix to the closed-flow proof.

**Theorem.** For every integer $n$ there is a smooth forward free elastic flow of closed regular plane immersions of turning number $n$, with exactly six simple curvature zeros on every slice, such that
$$
             \lim_{t\to\infty}\frac{L_{\rm ph}(t)}{t^{1/4}\log t}
                          =2\,2^{1/4}\omega>0 .
$$
Here $0.115035<\omega<0.115036$ is independent of $n$.

The construction uses the whole transition between opposite circular ends. We solve on an interval with two moving ends and impose no parity at its interior reference point. There are two scalar conditions to achieve closure. We show that two independent changes of the **initial curvature** near the positive end provide both degrees of freedom, even after correcting the changes to solve the homogeneous linearized evolution.

## 1. Evolution on an interval containing the transition

Write $\tau=\tfrac12\log(1+2t)$ and normalize physical lengths by $(1+2t)^{1/4}$. Denote the ends of the arc by $s_\epsilon=\epsilon l_\epsilon(\tau)$ for $\epsilon=\pm1$, with $l_\epsilon>0$. The fixed-arclength curvature equation and the chosen tangential field are
$$
\begin{aligned}
 F&=k_{ss}+k^3/2,\\
 G[k](s)&=-k(s)k_s(s)+k(0)k_s(0)+
                 \int_0^s\big(k_r^2+(1-k^4)/2\big)\,dr,\\
 k_\tau&=\mathcal B(k)=-k_{ssss}-\tfrac52 k^2 k_{ss}
          -3k k_s^2-k^5/2+k/2+G[k]k_s,\\
 l_\epsilon'&=-\epsilon G[k](s_\epsilon),\qquad
                     k_s(s_\epsilon)=k_{sss}(s_\epsilon)=0 .
\end{aligned}                                                       \tag{1}
$$
Integrals from zero to a negative number are signed. The center term $k(0)k_s(0)$ enforces $G(0)=0$ even for asymmetric perturbations. We still have $G_s=1/2-kF$ and $\mathcal B(k)=(-F_s+kG)_s$. At the endpoints $s_\epsilon'=-G(s_\epsilon)$.

Choose reference lengths
$$
    L_\epsilon=L_0+\epsilon\, n\pi/2+\omega\tau,\qquad L=L_0+\omega\tau,
$$
with $L_0$ so large that $L/2\le L_\epsilon\le 3L/2$. Write $I(\tau)=[-L_-,L_+]$ in the reference coordinate $x$. Each subscript $+$ or $-$ indicates the corresponding value of $\epsilon$. On the side $\epsilon x\ge0$, use the stationary truncation
$$
       K(x,\tau)=\epsilon+\chi(\epsilon x/L_\epsilon)(U(x)-\epsilon)
$$
with the cutoff of Section 3 of the closed-flow proof. Both expressions agree with the smooth whole-line profile near zero. In particular $K=U$ on both inner tenths. The profile is odd, $G_*=G[U]$ is odd and both converge exponentially to their respective limits $\epsilon,-\epsilon\omega$, with derivatives of every fixed order.

All estimates below are for a fixed integer $n$. The constants may depend on the profile and $n$ but are uniform for sufficiently large $L_0$.

## 2. The linear operator near the transition and the two tails

On the whole line the variation of the primitive at $K$ is
$$
 \mathcal G_K u=-K u_x+K_x u-K_x(0)u(0)+K(0)u_x(0)
                      -2\int_0^x(K_{rr}+K^3)u\,dr.                    \tag{2}
$$
The two trace terms result from differentiating the center term in (1) and integrating $2K_x u_x$ by parts. In particular the term $-U'(0)u(0)$ is generally nonzero.

Let $A=D\mathcal B(U)$ on $H^4(\mathbb R)\subset L^2(\mathbb R)$. Set
$$
     A_0=-\partial_x^4-\tfrac52\partial_x^2-2,\qquad
     A_\infty=A_0-\omega\operatorname{sgn}(x)\partial_x .
$$
Then $A-A_\infty$ is bounded from $H^2$ into $L^2$ and compact from $H^4$ into $L^2$. Indeed $G_*+\omega\operatorname{sgn}(x)$ is bounded and exponentially small at both ends. Its jump at zero is harmless as a multiplier into $L^2$. The additional trace term in (2) is multiplied by $U'$, giving a bounded finite-rank map from $H^2$ into $L^2$. The integral kernel in (2) after multiplication by $U'$ is square integrable by $\int |x||U'|^2<\infty$. The remaining local terms have at most two derivatives and decay exponentially in their coefficients.

The Fourier estimate $\|\partial_x(\lambda-A_0)^{-1}\|\le8$ on $\operatorname{Re}\lambda>-1/4$ holds directly on the whole line. Multiplication by $\operatorname{sgn}(x)$ has norm one on $L^2$, so the same Neumann series with $8\omega<1$ applies. The compact perturbation argument and the Fourier multiplier in time in Section 2 of the closed-flow proof give a right inverse for $\partial_\tau-A$ on positive time with the bound (8) there for arbitrarily small $\eta>0$. As before its initial trace is free.

Let $X,Y$ be the two weighted spaces in Section 3 there on $I(\tau)$, now with even traces $u_x=u_{xxx}=0$ at both ends. Put $A_L=D\mathcal B(K)$ and $\mathcal L=\partial_\tau-A_L$. With $\sigma>0$ sufficiently small,
$$
\begin{aligned}
 \|\mathcal B(K)-K_\tau\|_{L^2(I)}
       +\max_\epsilon |G[K](\epsilon L_\epsilon)+\epsilon\omega|
                         &\le C e^{-\sigma L},\\
 \|(A_L-A)u\|_{L^2(I)} &\le C e^{-\sigma L}\|u\|_{H^2(I)} .
\end{aligned}                                                       \tag{3}
$$
The [signed residual estimate](../SignedEstimate/README.zh.md) proves the first line with an explicit rate $1/512$ and gives a comparison lemma for smooth functions of the local state. The [spatial operator comparison](../OperatorEstimate/README.zh.md) treats the second line in the outward coordinates of either arm, including the origin trace and the full Volterra term. The [signed estimates](../SignedComparison/README.zh.md) then give both inequalities on the original interval with the same constant and rate, using the integral $H^2$ norm for arbitrary smooth perturbations.

These follow from the same truncation estimates as (9) of the closed-flow proof applied to each side, with $L_\epsilon\ge L/2$. At the center the profiles and all the coefficients in the trace terms agree. On the outer region $\epsilon x\ge L_\epsilon/5$, $A_L=A_0+G[K](\epsilon L_\epsilon)\partial_x$. Fix the weight $0<\eta<\min(1/8,\sigma\omega/2)$ on an admissible resolvent line, decreasing $\sigma$ first if necessary to include the errors in Section 3 below.

The uniform $C_\tau H^2$ trace estimate (10) and the right inverse (11) in the closed-flow proof hold on the new interval. To see this, use three charts, the whole-line chart at the center and the two end charts
$$
                         y=L_\epsilon-\epsilon x .
$$
Use the cutoffs of Section 4 of that proof separately on the two sides with variable $\epsilon x/L_\epsilon$. The central cutoff equals one near the center, and the two end cutoffs vanish there. For the trace estimate extend in each chart by zero past the support and evenly across its endpoint when there is an endpoint. For the inverse, solve the center equation on the whole line and the other two equations by the zero-initial-trace $A_0$ inverse with even reflection. In each end chart the term $+\omega\partial_y$ from the time derivative at fixed $x$ matches $-\epsilon\omega\partial_x$. The commutators involving (2) vanish, since whenever $K'\ne0$ the central cutoff is one and each end cutoff is zero on the entire interval from the center to $x$, also in a neighbourhood of the center. The remaining commutators are bounded by $C/L_0$. The same Neumann inversion gives
$$
      \mathcal L R_L=I,\qquad \|R_L f\|_X\le C\|f\|_Y,\qquad
      \sup_{\tau\ge0} e^{\eta\tau}\|u(\tau)\|_{H^2(I(\tau))}\le C\|u\|_X .
                                                                        \tag{4}
$$

The [two-arm inverse for the truncated operator](../PhysicalInverse/README.zh.md) proves the right-inverse assertion and a continuous trace bound for its output. The last inequality of (4) for arbitrary fields has a wider domain.

## 3. Two closure parameters

At time zero choose the reference position and tangent angle at $x=0$ to be zero. For a curvature $H$ on $I(0)$ let $\theta_H(x)=\int_0^x H$, $T_H=(\cos\theta_H,\sin\theta_H)$, $N_H=iT_H$, $X_H(x)=\int_0^x T_H$. In this section use $b_\epsilon=\epsilon L_\epsilon(0)$ and $K_0=K(\cdot,0)$. Define
$$
 \Theta(H)=\int_{b_-}^{b_+}H,\qquad
 Q_\epsilon(H)=X_H(b_\epsilon)\cdot T_H(b_\epsilon),\qquad
 \mathcal C(H)=\big(\Theta(H)-n\pi,\ Q_+(H)-(-1)^n Q_-(H)\big).
$$
For an arbitrary added center position $C$, each $Q_\epsilon$ would have the additional term $C\cdot T_H(b_\epsilon)$. On the first scalar constraint the two added terms cancel in the second one. The angular origin also has no effect on the closure conditions. The primitive for $X_H$ in this section is valid at time zero. Its later center value will be evolved separately.

The choice of reference lengths ensures
$$
                   |\mathcal C(K_0)|\le C e^{-\sigma L_0}.            \tag{5}
$$
Indeed the integral over the positive side equals $L_+(0)+c_U+O(e^{-\sigma L_0})$ where $c_U=\int_0^\infty(U-1)$. By oddness the negative side contributes $-L_-(0)-c_U+O(e^{-\sigma L_0})$. The difference of reference lengths is $n\pi$. On either terminal circle $X_{K_0}=C_\epsilon-\epsilon N_{K_0}$ with $|C_\epsilon|\le C e^{-\sigma L_0}$ by the exponential position estimate on the profile and the truncation error integrated twice. This also bounds $X_{K_0}$ uniformly on the initial interval.

Let $\beta=D\mathcal C(K_0)$. In addition to $D\Theta\,v=\int_I v$ we have, for either sign,
$$
        DQ_\epsilon(K_0)v
                =\int_0^{b_\epsilon}
                   \big(X_{K_0}(x)\cdot N_{K_0}(b_\epsilon)\big)v(x)\,dx .
$$
This follows by differentiating the cosine integral, including the variation of the endpoint tangent. For the negative endpoint both nested integrals are signed, so exchanging their order gives the same formula. Hence $\|\beta\|_{L^2\to\mathbb R^2}\le C\sqrt{L_0}$, and the remainder $R_\mathcal C(v)=\mathcal C(K_0+v)-\mathcal C(K_0)-\beta v$ has the same bound (13) as in the closed-flow proof by adding the two one-sided estimates. The [signed Fréchet derivative](../SignedReadings/README.zh.md) verifies both weights and the quadratic Lipschitz bound on the product of the two $L^2$ spaces.

Use the following [explicit right-end correction](../ControlLaw/README.zh.md). Write $l=L_+(0)$, $m=L_-(0)$ and $y=L_+(\tau)-x$. Choose a smooth unit-mass bump $b(y)=l^{-1}\zeta(y/l)$ supported in $l/4<y<l/2$. Set
$$
    w=b+b'',\qquad v=(-2b\sin y+b'\cos y)'.
$$
Integration by parts gives $(\int w,\int v)=(1,0)$ and $(\int w\cos y,\int v\cos y)=(0,-1)$. On this part of the initial terminal circle the second weight is exactly $c-\cos y$, with $c$ uniformly bounded. For $z=(z_1,z_2)$ use
$$
    Vz=z_1 e^{-2\tau} w(y)+(z_2-cz_1)e^{-\tau/2} v(y)
$$
on the right arm and zero on the left. Then $\beta(Vz)(0)=z$ exactly. All spatial derivatives vanish near the center and both endpoints. In particular the localized nonlocal term of the reference operator vanishes on $Vz$.

For the reference operator let $Fz=\mathcal L_{\rm ref}Vz$. The transport terms cancel in $y$. The remaining spatial expressions are $w^{(4)}+\tfrac52 w''$ and $v^{(4)}+\tfrac52 v''+\tfrac32 v$, each bounded by $C/l^2$ since the second polynomial annihilates sine and cosine. The support has length at most $l$, and the exponential factors give
$$
     \|Vz\|_X\le C|z|/\sqrt l,\qquad
     \|Fz\|_Y\le C|z|/(l\sqrt l).
$$
Let $S$ be the reference right inverse and $Bf=\beta(Sf)(0)$. Then $\|B\|\le C\sqrt l$ since $m\le 4l$. To solve the [joint system](../ClosureSystem/README.zh.md) $f+Fz=g$, $Bf+z=h$, invert $I-BF$ in two dimensions. Its distance from the identity is at most $C/l$. Thus $S_* (g,h)=Sf+Vz$ solves the constrained reference problem with norm bounded by $C(\|g\|_Y+|h|/\sqrt l)$.

Finally write $\mathcal L=\mathcal L_{\rm ref}-T$ and hold $h$ fixed. Solve $f-TS_*(f,h)=g$ by inverting $I-TS_*(\cdot,0)$ using (3). The [resulting bounded linear solution](../EquationSix/README.zh.md) $u=S_*(f,h)$ satisfies, uniformly for $|n\pi|\le L_0$,
$$
     \mathcal L u=g,\qquad \beta u(0)=h\in\mathbb R^2,\qquad
     \|u\|_X\le C\left(\|g\|_Y+\frac{|h|}{\sqrt{L_0}}\right).          \tag{6}
$$
This implies the bound $C(\sqrt{L_0}\|g\|_Y+|h|)$ used below. The construction leaves the angular origin and the center position free.

## 4. Nonlinear matching with two moving boundaries

Put $l_\epsilon=L_\epsilon+a_\epsilon$ and use the same cutoff $\rho$ as in Section 6 of the closed-flow proof. The reference coordinate becomes
$$
   s=x+\sum_{\epsilon=\pm1}\epsilon a_\epsilon(\tau)
                   \rho(\epsilon x/L_\epsilon),\qquad
   a_\epsilon(0)=0,\qquad J=\partial_x s,\qquad D=J^{-1}\partial_x .
$$
Extend $\rho$ by zero on the negative axis. The two changes have disjoint supports where the base curvature is already $\epsilon$. The norm for $a$ is the sum of the two $Z$ norms from that proof, namely $\sum_\epsilon\|e^{\eta\tau/2}a_\epsilon'\|_2$, and it controls both supremum norms. The coordinate is unchanged near zero. For $H=K+u$ use
$$
   G_a(H)=-H D H+H(0)H_x(0)
       +\int_0^x\big(H_x^2/J+(1-H^4)J/2\big)\,dr .
$$
Then $G_a(K)=G[K]$ and $D K=K_x$. Let $\mathcal B_a$ denote the expression in (1) with derivatives $D$ and this primitive. Put $R_G=G_a(K+u)-G[K]-\mathcal G_K u$. The exact system is
$$
 \begin{aligned}
 \mathcal L u={}&\mathcal B(K)-K_\tau
       +\mathcal B_a(K+u)-\mathcal B(K)-A_L u+s_\tau D(K+u),\\
 a_\epsilon'-\Gamma_\epsilon u={}&-\epsilon G[K](\epsilon L_\epsilon)-\omega
                          -\epsilon R_G(\epsilon L_\epsilon),
       \qquad \Gamma_\epsilon u=-\epsilon(\mathcal G_K u)(\epsilon L_\epsilon),\\
 \beta u(0)={}&-\mathcal C(K_0)-R_\mathcal C(u(0)).
 \end{aligned}                                                       \tag{7}
$$
The time derivative $s_\tau$ is at fixed $x$. The [two nonlinear length equations](../NonlinearLengths/README.zh.md) and the initial closure equation can first be solved together for prescribed small curvature forcing. The last equation uses $a_\epsilon(0)=0$. The extra center trace in (2) gives
$$
     |\Gamma_\epsilon u|\le C\sqrt L\,\|u\|_{H^2(I)},
$$
which is sufficient for the estimate in $Y_2=L^2(e^{\eta\tau}d\tau)$. The [weighted endpoint functionals](../EndpointVelocity/README.zh.md) include the trace term and the change of sign in the left length equation. Solve the first and third linear equations by (6), then integrate each second equation from zero. By (6) and the weighted bound for the endpoint functionals, the [linear left side](../LinearSystem/README.zh.md) has a right inverse of norm at most $C\sqrt{L_0}$ from $Y\times Y_2^2\times\mathbb R^2$ to $X\times Z^2$. In particular the bound $C L_0$ suffices for the contraction below.

For clarity, write $m=\|u(\tau)\|_{H^2(I)}$ and $|a|=|a_+|+|a_-|$. Relative to the estimates (17) of the closed-flow proof, the new nonlinear center term is $u(0,\tau)u_x(0,\tau)$, bounded by $C m^2$ by the [one-dimensional trace inequality](../EveryTime/README.zh.md). Thus the primitive estimates on both sides are
$$
 \|\mathcal G_K u\|_\infty\le C\sqrt L\,m,\qquad
 \|R_G\|_\infty\le C(m^2+|a|m),\qquad
 \|R_G\|_{L^\infty(\operatorname{supp}K_x)}\le C m^2 .
$$
The [exact splitting](../PrimitiveSplit/README.zh.md) writes $R_G=Q+T$. Every term of $Q$ contains at least two factors of $u,u_x$. The term $T$ vanishes along the integration path to the support of $K_x$ on either side, so $K_x R_G=K_x Q$. The differences of the center terms cost $C(m_1+m_2)\|\Delta u\|_{H^2}$. All the differential and time-coordinate estimates (18) of the closed-flow proof apply on both sides. In fact, $D^j-\partial_x^j$ has coefficients of size $C|a|/L$ on the two constant portions for $1\le j\le4$, and $|s_\tau|\le C\sum_\epsilon(|a_\epsilon'|+|a_\epsilon|/L)$ there. The [five-coefficient expansion](../FiveCoefficients/README.zh.md) separates all derivatives of the perturbation from their low-order multipliers and leaves the continuous term $K_x Q$. The unchanged local coefficients and derivatives across zero are smooth. With $M$ denoting the $X\times Z^2$ norm, the nonlinear data of (7) have difference bound
$$
             C L_0^2(M_1+M_2)\|(\Delta u,\Delta a)\|_{X\times Z^2}
                        \qquad(M_i\le1).
$$
The [independent terms](../StaticInputs/README.zh.md) have norm $C e^{-\sigma L_0}$ by (3), (5) and $\eta<\sigma\omega/2$. The [contraction for all three equations](../EquationSeven/README.zh.md) on the ball of radius $e^{-\sigma L_0/2}$ as in Section 7 of the closed-flow proof gives a solution of (7), hence [the moving-coordinate form of (1)](../MovingEvolution/README.zh.md), on the entire positive time half-line, with
$$
                    l_\epsilon=L_\epsilon+O(1).                       \tag{8}
$$

## 5. Smoothing and reconstruction at a moving center

Let $d=l_++l_-$, $z=(s+l_-)/d$ and $V(z,\tau)=k(s,\tau)$. The local time regularity $C H^2\cap L^2H^4$ and $V_\tau\in L^2L^2$ on bounded time intervals follow by (4) and the coordinate change, exactly as in the closed-flow proof. The endpoint speeds are continuous up to the initial time by (1) and continuity of the $H^2$ traces. In the fixed interval $[0,1]$ the transport coefficient before the factor $1/d$ is
$$
     B=G[k](s)-(1-z)G[k](-l_-)-zG[k](l_+).
$$
It vanishes at either end, with derivative
$$
         B_z=d(1/2-V(d^{-2} V_{zz}+V^3/2))
                     +G[k](-l_-)-G[k](l_+).
$$
This derivative has mean zero and is even under either endpoint reflection. The curvature $V$ extends evenly at both ends to a $2$-periodic $H^4$ function at almost every time, and the transport coefficient extends oddly. The Duhamel argument in Section 8 of the closed-flow proof with $d$ replacing $l$ therefore yields spatial smoothness at all positive times, hence time smoothness by the equations. More explicitly, after obtaining spatial regularity of every order, the integral formulas for $G$ in the fixed interval evaluate smooth spatial data at $z=l_-/d$. The equations give one more continuous time derivative of $l_\pm,V$ at each iteration.

At the center one must evolve the position as well as the angle. Choose
$$
 \begin{aligned}
    \theta_c(0)&=0,& \theta_c'&=-F_s(0,\tau),\\
    C(0)&=0,& C'&=-F(0,\tau)N_c-C/2,\qquad N_c=i(\cos\theta_c,\sin\theta_c).
 \end{aligned}
$$
The traces $F(0,\tau),F_s(0,\tau)$ are in $L^2$ on every bounded time interval by $L^2H^4$ and the uniform $H^2$ bound there. The center coordinate is unchanged near zero. These ODEs have absolutely continuous solutions up to time zero, smooth at positive times. Define
$$
 \theta(s,\tau)=\theta_c(\tau)+\int_0^s k,\qquad
 T=(\cos\theta,\sin\theta),\quad N=iT,\qquad X(s,\tau)=C(\tau)+\int_0^s T .
$$
At fixed $s$, (1) gives $\theta_\tau=-F_s+kG$, since $G(0)=0$. The spatial derivative of $-FN+GT-X/2$ is $T_\tau$ and its center value equals $C'$. Thus
$$
                            X_\tau=-FN+GT-X/2.                         \tag{9}
$$
This derivation includes the term $-C/2$ at the center.

## 6. One fixed reflection axis and the integer turn

Write $\theta_\epsilon=\theta(s_\epsilon,\tau)$, $T_\epsilon=T(s_\epsilon,\tau)$ and $q_\epsilon=X(s_\epsilon,\tau)\cdot T_\epsilon$. At positive times,
$$
 \theta_\epsilon'=-F_s(s_\epsilon)+k(s_\epsilon)(G(s_\epsilon)+s_\epsilon')=0,
 \qquad
 \frac{d}{d\tau}X(s_\epsilon,\tau)=-F(s_\epsilon)N(s_\epsilon)-X(s_\epsilon)/2 .
$$
In particular $q_\epsilon'=-q_\epsilon/2$. The center and curvature traces ensure continuity of these angles and projections to the initial time. Conditions (7) give
$$
   \theta_+-\theta_-=n\pi,\qquad T_+=(-1)^n T_-,\qquad
   q_+=(-1)^n q_-
$$
at every time. The normalized projections here include the term $C(\tau)\cdot T_\epsilon$, with no assumption on its size.

The two lines normal to the endpoint tangents through the respective endpoints therefore coincide. In normalized coordinates their common equation is $Z\cdot T_+=q_+(0)e^{-\tau/2}$. After returning to physical coordinates by multiplication by $e^{\tau/2}=(1+2t)^{1/4}$, the common axis is the **fixed affine line**
$$
                            Z_{\rm ph}\cdot T_+=q_+(0).
$$
It need not pass through the origin. Perform the reflection in physical coordinates so that the reflecting map has no time derivative. Equation (9) gives physical normal speed $-F_{\rm ph}$ on the first arc, since $\tau_t=(1+2t)^{-1}$. The same holds on its reflected reverse. Both endpoints lie on the axis and the tangent matches after the simultaneous reversal and reflection. The curvature at each join extends evenly to all orders by Section 5. In the fixed parameter $z$ the arclength density is constant across both pieces, so the resulting closed immersion is smooth in space and time. The signed curvature integral on the second piece equals that of the first because reflection and parameter reversal each reverse its sign. The full turn is $2n\pi$.

The full physical length by (8) is
$$
  2(1+2t)^{1/4}(l_++l_-)
   =4(1+2t)^{1/4}\left(L_0+\frac{\omega}{2}\log(1+2t)+O(1)\right).
$$
By the simple-zero tests for the original profile it has three simple zeros on the whole line, one at the center and one on each side. Here the perturbed curvature need not vanish at the center. Nevertheless $K+u$ approaches $U$ in $C^1$ on the expanding interval by (4) and the cutoff estimate. Its three simple zeros persist, with no additional zeros since $U$ stays away from zero outside small neighbourhoods of those points. The increasing coordinate change preserves their simplicity. Each lies strictly inside the first arc, yielding exactly six on the closed curve. Starting at sufficiently late positive time and removing tangential velocity by a smooth relabelling on the parameter circle gives the asserted smooth forward flow and preserves its length asymptotics.

## 7. What carries the extra length

Write $\rho=(1+2t)^{1/4}$, $E_{\rm ph}=\tfrac12\int k_{\rm ph}^2\,ds_{\rm ph}$ and $M_U=\sup_{\mathbb R}|U|$. On the trajectories just constructed one has
$$
 \frac{\rho E_{\rm ph}}{\log t}\longrightarrow\omega,\qquad
 \frac{2L_{\rm ph}E_{\rm ph}}{(\log t)^2}\longrightarrow 4\omega^2,\qquad
 \rho\max|k_{\rm ph}|\longrightarrow M_U .
$$
Moreover the positions divided by $\rho$ remain in a bounded disk, and the probability measures obtained by giving equal weight to equal arclengths in these coordinates converge weakly to uniform measure on the unit circle. Thus any increase in the number of turns along each circular part is compatible with the same prescribed net turning number.

Indeed, on the unreflected arc of normalized length $d$ we have
$$
             \|k-U\|_\infty\le C e^{-\eta\tau}
                               +C e^{-\sigma' L}
$$
for some $\sigma'>0$, with $U$ evaluated at actual normalized arclength $s$. By (4) this holds before changing coordinates, and the coordinate change is bounded and supported in the exponentially converging tails. Hence $\int k^2\,ds=d+O(1)$ on this arc, since $U^2-1$ is integrable on the line. The supremum tends to $M_U$ by exhaustion. Apply (8) and double the integrals for the reflected copy to get the three limits.

The central forcing $F(0,\tau)$ belongs to $L^2(e^{2\eta\tau}d\tau)$ by the spatial trace of $u_{xx}$ from $L^2_\tau H^4_x$ with the weight, (4), and $U(0)=U''(0)=0$. It is integrable in time. The equation for $C$ in Section 5 gives $C(\tau)\to0$ by convolution with the decaying exponential. If $X_U$ is the original profile with initial tangent $(1,0)$, integrating the curvature error twice now gives
$$
     \sup_{-l_-\le s\le l_+}|X(s,\tau)-C(\tau)-
                \exp(i\theta_c(\tau))X_U(s)|\le d^2\|k-U\|_\infty\to0 .
$$
The [formal proof](../ArcDisk/README.zh.md) gives a sharper estimate. For $T=e^{i\theta}$, write $P$ for the profile in its moving frame, with $P'=1-iUP$. Then $(X-TP)'=i(U-k)TP$. Since $P(0)=0$ and $|P|\le A+1$, comparison of the angles gives a position error at most $2(A+1)|s|\|k-U\|_\infty$ after subtracting the center. To fix the center, the formal proof uses the [integrable endpoint force error](../OuterHeight/README.zh.md) and the fixed terminal tangent on the left arm.

By Part I, the profile approaches a circle on each end. Its angle differs from $\epsilon s$ by a constant plus an exponentially small error there. For a continuous test function the averages over complete turns of the limiting circular motion all equal its circle mean, independently of the angular origin. The two bounded remainders and any fixed central arc have relative length tending to zero. Uniform continuity gives the stated convergence on the first arc. On the second arc use reflection in the normalized line of Section 6, whose distance to the origin tends to zero. These conclusions persist under a fixed time translation.


## Verification

[Theorem on all integer turns](../../LengthGrowth/TwoEnds/SixAllTurns.lean) proves the smooth pure normal flow, exactly six simple inflections at every time, and the common logarithmic length growth. [Proof guide](../SixAllTurns/README.zh.md). The [energy and peak conclusions](../AllTurnEnergy/README.zh.md) of Section 7 now hold on this same family in every turning class. The [zero-turn case](../SixFlow/README.zh.md), including the count of six simple inflections on every time slice, has an [unconditional Lean proof](../../LengthGrowth/Inflections/SixInflections.lean). For this case, [all three limits in Section 7](../EnergyPeaks/README.zh.md) and the [disk bound and weak limit for all continuous tests](../AllTests/README.zh.md) hold on the very same six-inflection solution. The [asymmetric three-zero criterion](../TwoSides/README.zh.md) in Section 6 is proved with explicit uniform tolerances, without fixing the central zero. [Independent cutoffs, the reflected count and material changes of parameter](../DoubleCount/README.zh.md) are also covered.

The [signed projection formulas, common-axis equivalence and estimate (5)](../CommonAxis/README.zh.md) are proved directly for the two truncated ends. A [one-sided nonlinear correction](../ExactClosure/README.zh.md) enforces both initial constraints exactly for each integer, with a smooth perturbation exponentially small through four derivatives. The [closed initial immersions](../InitialLoops/README.zh.md) have exactly the requested turn and six simple inflections. The [moving-interval construction](../EquationSeven/README.zh.md) leads to a [classical curvature equation](../NeumannClassical/README.zh.md), a [common reflection axis](../EvolutionAxis/README.zh.md), and a [smooth normal evolution with the claimed length coefficient](../MaterialGrowth/README.zh.md) for every integer turn.

A [common weight for the odd and even center and the flat ends](../EvenLines/README.zh.md) is available for real-preserving operators with compact corrections bounded in the two-derivative norm. The [centered first variation](../CenteredVariation/README.zh.md) proves (2) on both sides, identifies the trace correction in the even sector and instantiates the three half-line solution operators for the same front. The [whole-line domain and its two restrictions](../WholeLineDomain/README.zh.md) are identified via absolutely continuous representatives, with all four transmission conditions proved in both directions. The [whole-line right inverse](../CentralEvolution/README.zh.md) includes the continuous spatial trace at every time, the unweighted weak equation and a common weight with the zero-initial flat end charts.

The [coupled correction](../CoupledWindows/README.zh.md) inverts the two window errors together on the product forcing space. Its norm bound is independent of the two sufficiently large initial lengths. The [pasted equation](../ArmRegularity/README.zh.md) uses only the fields on the moving interval. Its low-order part is the central cutoff times the frozen defect. The [reference right inverse](../PairedInverse/README.zh.md) has one bound for all pairs of sufficiently large lengths, including the continuous trace of the output.

The [combined manuscript](LogarithmicGrowth.tex) presents all three parts. Formal results in [RotatingTwoModes](../../LengthGrowth/ActualFlow/RotatingTwoModes.lean), [TurningJoin](../../LengthGrowth/ActualFlow/TurningJoin.lean) and [TwoEndGrowth](../../LengthGrowth/ActualFlow/TwoEndGrowth.lean) cover the two-mode inverse, the endpoint geometry and the two moving lengths respectively. [Audit record](AllTurningVerification.json). See also the [main verification guide](Verification.md) for the scope of each checked theorem.
