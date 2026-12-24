# Closed rotating expanders at the sharp pitch scale

**The main theorem has an analytic proof in Lean.** [Theorem and audit](../RotatingExpanders/README.zh.md) · [Proof guide](../RotatingFamily/README.zh.md)

We construct smooth closed, noncircular, **genuinely rotating** free-elastic expanders. Their turning number is zero. The pitch has a nonzero leading coefficient at the scale of the upper bound in [SmallPitchLimits.md](SmallPitchLimits.md). The sign needed for closure follows by an angle comparison and a differential inequality on a single limiting orbit. All closing parameters of the actual curves are obtained by a continuous existence argument.

Use positive quarter rotation $J$, $T=X_s$, $N=JT$, $T_s=kN$, and put
$$
 \mathcal D=a\,\mathrm{Id}+bJ,\qquad a>0,\quad a^2+b^2=1,\qquad
 F=k_{ss}+k^3/2=-\mathcal D X\cdot N,\qquad G=\mathcal D X\cdot T,
 \qquad S=(k^2/2)T+k_sN,\quad A^2=\max |S|.
$$
Write $U''=-U^3/2$, $U(0)=\sqrt 2$, $U'(0)=0$, $P$ for its least period and $\gamma$ for the mean of $U^2/2$. Thus $P^2\gamma=8\pi$ by the [oscillator quadrature](ShortPeriodClassification.md).

**Theorem.** For every sufficiently large even integer $n$ there is a primitive closed immersion as above with exactly $n$ zeros of curvature, all simple, and $b>0$. It is centrally symmetric, passes twice through its center with crossing angle tending to $\pi/2$, and admits no line reflection. Its turning number is zero. The solutions may be chosen such that as $n\to\infty$,
$$
 \begin{aligned}
 A&\to\infty,\qquad
 (b/a)A^{2/3}\longrightarrow
          -\frac{4(3\gamma)^{1/6}}{\pi}\,C_{\rm f}>0,\\
 L/A&\longrightarrow 2\sqrt{3\gamma}(1+1/\gamma),\qquad
 n/A^2\longrightarrow\sqrt{3\pi/8},
 \end{aligned}                                                        \tag{1}
$$
where $C_{\rm f}\le-1/100$ is defined in Section 3. Reflection supplies the opposite sign of rotation. In particular the asymptotic power in the universal high-stress pitch estimate is sharp even for primitive closed curves of turning number zero. There are infinitely many different similarity classes.

The slow limit is the same diameter followed at two different speeds as in [RadialWave.md](RadialWave.md). Here the two boundary points have $X=0$ and $k=0$. The radial departure has a definite signed transverse offset on entering the oscillating return. A small rotation of the generator cancels this offset. The cancellation is required at the center and can be adjusted independently of the phase of the curvature.

## 1. A radial arc from the center

Writing $v_0=k_s$, the support equations are
$$
 k_s=v_0,\quad (v_0)_s=F-k^3/2,\quad F_s=kG-b,\quad G_s=a-kF.            \tag{2}
$$
Take $T(0)=E=(1,0)$ and $k(0)=F(0)=G(0)=0$. Then $X=\mathcal D^{-1}(GT-FN)$ has $X_s=T$, and $S_s=FN$. The bounds these identities give on finite intervals ensure global existence. The free initial slope will be selected by a boundary condition near arclength $R$.

Fix any compact interval of strictly positive values of $B$, to be specified at closure. Set
$$
 \delta=R^{-2/3},\qquad b=B\delta,\qquad a=\sqrt{1-b^2},\qquad
 \rho=(1+s)^{1/3},\qquad t=\tfrac34(\rho^4-1),\qquad D=t(R),
 \qquad \sigma=\rho^{-4}.
$$
For $0\le s\le R$ put $y=(k/\rho,v_0/\rho^2,F/\rho^3)$, $q=G/\rho^3$, and let $\theta$ be the real tangent angle from $E$ starting at zero. Dots here denote $t$ derivatives. Then
$$
 \begin{aligned}
 \dot y_1&=y_2-\sigma y_1/3,\qquad
 \dot y_2=y_3-y_1^3/2-2\sigma y_2/3,\qquad
 \dot y_3=q y_1-\sigma y_3-b\sigma,\\
 \dot q&=\sigma(a-q)-y_1y_3,\qquad \dot\theta=y_1 .
 \end{aligned}                                                        \tag{3}
$$
Impose $q(0)=y_1(0)=y_3(0)=0$ and
$$
                  l(y(D))=\lambda,\qquad l(y)=(y_1+y_2+y_3)/3
$$
for a fixed sufficiently small $\lambda>0$. We claim that for all sufficiently large $R$ we have a continuous family of solutions, depending on $B,R$, with
$$
 |y(t)|\le C H(t),\qquad
 H(t)=b\sigma(t)+\lambda e^{-\mu(D-t)},\qquad 0<\mu<1/2.               \tag{4}
$$
Fix $\mu$, for example $1/4$. Write $q_0=1-\rho^{-3}$, and let $M(t)$ be the linear part of the $y$ equations with $q=q_0$. It tends to $M_\infty y=(y_2,y_3,y_1)$. For $\|y\|_H=\sup |y|/H$ the linear bound is
$$
 \|y\|_H\le C\left(\frac{|y_1(0)|+|y_3(0)|}{H(0)}
         +\frac{|l(y(D))|}{H(D)}+\|\dot y-M(t)y\|_H\right).             \tag{5}
$$
The constant is uniform for $0<\lambda\le1$. Indeed suppose the bound fails along $R\to\infty$, normalize the left side to one and let the three data terms tend to zero. Translate a maximizing point to zero and divide by $H$ at that point. The weight ratio at displacement $x$ is bounded by $1+4|x|/3+e^{\mu|x|}$. Hence the translated solutions converge along a subsequence on compact subintervals to a homogeneous solution with norm one at the marked point. Convergence up to any finite limiting endpoint follows by the same derivative bound.

At bounded distance from $t=0$, the limiting solution on the initial half-line decays, since the second weight term divided by $b$ tends to zero on compact intervals. In the $s$ variable the equation becomes $k'''=sk$, $k(0)=k''(0)=0$. Any nonzero first derivative forces at least linear growth of $|k|$ by positivity after a choice of sign, contradicting decay of $k/\rho$. If both ends recede, the eigenvalues $1,(-1\pm i\sqrt3)/2$ of $M_\infty$ exclude all nonzero solutions with the stated growth bound on the line. Near the terminal end only the real growing mode is possible on the left half-line, and $l=0$ at its endpoint excludes it. This proves (5). The three boundary conditions therefore give an invertible linear problem by finite-dimensional initial value theory.

For prescribed $y$, solve the scalar $q$ equation with zero initial value. It gives
$$
 |q-q_0|\le 1-a+\int_0^t |y_1 y_3|\,dt
       \le C\left[b^2+\|y\|_H^2(b^2+\lambda^2 e^{-2\mu(D-t)})\right].
$$
For two inputs the difference of their $q$'s satisfies the same bound with the first $b^2$ omitted and $\|y\|_H^2$ replaced by $(\|y\|_H+\|\tilde y\|_H)\|y-\tilde y\|_H$. Apply the inverse (5) with the prescribed data to
$(0,-y_1^3/2,(q-q_0)y_1-b\sigma)$. The prescribed boundary term and the fixed forcing cost at most $2C$ in (5). The remaining map has size and Lipschitz constant $O(b^2+\lambda^2)$ on each fixed ball. Taking a ball of radius $2C+1$ and then $\lambda$ sufficiently small and $R$ sufficiently large gives contraction and (4). This choice can be made uniformly for $B$ in the chosen interval. Continuity follows from the linear boundary problem and contraction, identifying nearby intervals by $t/D$.

Since $\int_0^D H\,dt=O(b\log R+\lambda)$, $T\cdot E>1/2$ on $[0,R]$. For $t\le D-M_0$ the angle is $O(b\log R+\lambda e^{-\mu M_0})$. Taking $R\to\infty$ and then $M_0\to\infty$ yields
$$
 \sup_{0\le s\le R}|X(s)/R-(s/R)E|\longrightarrow0,\qquad
 \sup_{0\le s\le R}|S(s)|/R^2\longrightarrow0.                         \tag{6}
$$
The last estimate follows directly from (4). All limits below are uniform on compact positive $B$ intervals for which the construction is made.

## 2. The limiting departure and the sign of the radial curvature

Set $x=R^{1/3}(s-R)$. On bounded $x$ intervals, $t-D=x+o(1)$, $\rho/R^{1/3}\to1$ and $\mathcal D X/R\to E$. Thus $(k/R^{1/3},v_0/R^{2/3},F/R,G/R)$ converges on subsequences to $(K,V,f,g)$ satisfying
$$
 K_x=V,\qquad V_x=f-K^3/2,\qquad f_x=Kg,\qquad g_x=-Kf,\qquad
 (f,g)=(-E\cdot N,E\cdot T).                                          \tag{7}
$$
Compactness for $x\le0$ follows from (3)–(4). For bounded positive $x$ use $|(S/R^{2/3})_x|\le|X|/R$ and $|X_s|=1$. In (7) the triple $z=(K,V,f)$ satisfies $l(z(0))=\lambda$, $|z(x)|\le C\lambda e^{\mu x}$ for $x\le0$. Also $g=\sqrt{1-f^2}$ on this half-line by the estimate for $q$.

This limiting orbit is unique. In $z_x=M_\infty z+O(|z|^3)$ the nonlinear term is Lipschitz with constant $O(\lambda^2)$ on the small ball. Project onto the growing line $\mathbb R(1,1,1)$ by $\Pi z=l(z)(1,1,1)$ and onto its orthogonal complement by $\Pi_s=\mathrm{Id}-\Pi$. For differences of two bounded small solutions integrate the growing equation back from zero and the stable equation forward from $-\infty$. The kernels have norms $e^{x-t}$ for $t\ge x$ and $e^{-(x-t)/2}$ for $t\le x$, respectively. Their combined integral is at most three, forcing the difference to vanish. Thus the full family converges.

The sign of the incoming branch follows from the same kernels. At any cut $x\le0$, put $m=l(z(x))$ and $H_x=\sup_{t\le x}|z(t)|$. Applying the two integral formulas with terminal component $m$ gives $H_x\le\sqrt3|m|+C H_x^3$ and $|\Pi_s z(x)|\le C H_x^3$. Thus $H_x\le 2\sqrt3|m|$ for small $\lambda$. The scalar $m$ never vanishes, since vanishing would force the zero solution. It is positive at zero and hence throughout. Consequently
$$
         z(x)=m(1,1,1)+O(m^3),\qquad m'=m+O(m^3).
$$
All three components are positive here. This also shows that different small positive terminal levels describe translates of the same orbit, by uniqueness at a common level. Reflection gives the negative branch.

### Optional initialization for the numerical enclosure

For the refinement in Section 3 we describe the positive branch explicitly by series in $r$, $r_x=r$. Start with $K_1=V_1=f_1=1$, $g_0=1$, the other coefficients of degrees zero and one zero. With brackets for coefficient extraction, for $j\ge2$ use
$$
 \begin{aligned}
 d_j&=[K(g-1)]_j,\qquad c_j=[K^3]_j,\qquad
 K_j=(d_j-jc_j/2)/(j^3-1),\\
 V_j&=jK_j,\qquad f_j=(K_j+d_j)/j,\qquad g_j=-[Kf]_j/j .
 \end{aligned}                                                        \tag{8}
$$
These are the coefficients of (7). For $j\ge1$, $|K_j|\le4^j/(4j^2)$ and the other three coefficients have absolute value at most $4^j/4$. Indeed the inductive bounds give $|d_j|,|[Kf]_j|,|c_j|\le4^j/8$ by $\sum_{i\ge1}i^{-2}<2$. Now $j^2(1/8+j/16)\le(j^3-1)/4$ for $j\ge2$ and (8) implies all four estimates. Thus the series converge for $|r|<1/4$ and $f^2+g^2=1$ by (7). Since $l(z)=r+O(r^2)$, a small $r_\lambda>0$ has $l(z)=\lambda$. With $r=r_\lambda e^x$ the series give the unique limit for $x\le0$, with all three components of $z$ positive. Changing $\lambda$ merely translates this orbit.

### No extra zeros before the departure

We prove that $v_0(0)>0$ and $k(s)>0$ for $0<s\le R$ once $R$ is sufficiently large. For bounded $t$, divide $y$ by $b$. The limiting equation in $s$ is
$$
     h'''=s h-1,\qquad h(0)=h''(0)=0,\qquad
     h(s)=\int_0^\infty e^{-\xi^4/4}\sin(s\xi)\,d\xi .
$$
Indeed (3)–(4) give compactness with $k/b=O(1/(1+s))$ in the half-line limit. The integral solves the equation by parts and decays by parts. The same initial positivity argument as for (5) gives uniqueness among decaying solutions. For $s>0$ this integral is positive by pairing consecutive positive and negative half-waves against the strictly decreasing weight. Also $h'(0)>0$. Compact convergence with the first derivative gives the assertion on bounded initial intervals.

For $t_*\to\infty$, $t_*\le D/2+O(1)$, translate (3) to $t_*$ and divide $y$ by $b\sigma(t_*)$. The limit on the line is bounded by (4), since on every fixed translated interval the weight ratio to $b\sigma(t_*)$ tends to one. Its equation is $\dot z=M_\infty z-(0,0,1)$, so $z=(1,0,0)$ is the only possibility. This again implies positivity. If $D-t_*$ is bounded, positivity follows from the positive limiting orbit.

For the remaining case $t_*-D/2\to\infty$, $D-t_*\to\infty$, write the exact equation on $[D/2,D]$ as
$$
 \dot y=(M_\infty+H_1(t))y-b\sigma(0,0,1),\qquad
                  \sup |H_1|\le C\lambda^2+o(1).
$$
Here $-y_1^3/2$ is written as $(-y_1^2/2)y_1$ and $q$ is the actual coefficient. Solve this same linear inhomogeneous equation for $z$ with $\Pi_s z(D/2)=\Pi_s y(D/2)$ and $l(z(D))=0$. The two kernels used above and a contraction give $\sup |z|\le C b\sigma(D)$, using $\sigma(D/2)\le2\sigma(D)$. On translating to $t_*$ and dividing $z$ by $b\sigma(t_*)$, we again obtain $(1,0,0)$ in the limit, since $H_1$ tends to zero there by (4) and the estimate on $q$.

Finally $d=y-z$ solves the homogeneous equation, starts on the growing line and has $l(d(D))=\lambda$. It lies in the positive cone $l(d)>0$, $|\Pi_s d|\le l(d)/2$. Indeed at the boundary of this cone with $l(d)>0$,
$$
 \frac{d}{dt}|\Pi_s d|\le-|\Pi_s d|/2+\|H_1\||d|,\qquad
 \frac{d}{dt}l(d)\ge l(d)-\|H_1\||d|.
$$
Thus the cone is invariant for sufficiently small $\lambda$, and so is its negative. The terminal condition rules out the negative cone and the zero solution. Hence $d_1>0$, giving $y_1(t_*)>0$ also in this last case. This exhausts all possible sequences of offending points.

## 3. A nonzero transverse limit

For the orbit (7) put
$$
 W_f=(K^2/2)T+VN,\qquad A_f=|W_f|,\qquad
 h=-W_f\cdot E=Vf-(K^2/2)g,\qquad
 B_f=JW_f\cdot E=-(K^2/2)f-Vg .
$$
Here $T=(g,f)$ and $N=JT$. We have $(W_f)_x=fN$, $h_x=f^2$. Since $h$ tends to zero on the negative end, $h>0$ everywhere. In particular $A_f>0$ and the orbit continues for all finite times by $|(W_f)_x|\le1$.

We claim that the positive unstable branch has
$$
             C_{\rm f}:=\lim_{x\to\infty}B_f/\sqrt{A_f}
                            \le -1/100.                        \tag{9}
$$
We give the estimates at large amplitude first. They use the outgoing formulas of [FrozenScattering.md](../ReflectedScattering/FrozenScattering.md), which follow locally from the differential equation without any seam condition. Let $e=W_f/A_f$, $\eta=E\cdot e$, $\zeta=E\cdot Je$, $I=\sqrt{A_f}\,\zeta$. Introduce phase $\phi$ by $K=\sqrt{A_f}U(\phi)$, $V=A_f v(\phi)$, $v=U'$, $u=U^2/2$. The phase origin is immaterial here. The relation $u^2+v^2=1$ gives
$$
 T=ue-vJe,\qquad N=ve+uJe,\qquad p=E\cdot N=v\eta+u\zeta .
$$
Consequently $(A_f)_x=-pv$, $e_x=-(pu/A_f)Je$ and $\phi_x=\sqrt{A_f}+Up/(2A_f)$. With
$$
 \Psi=\tfrac16 U^3(\eta^2-\zeta^2/2)-\tfrac12 Uv\eta\zeta,\qquad
 \chi=\tfrac13 Uv(\eta^2-\zeta^2)+\tfrac13 U^3\eta\zeta,
 \qquad J_f=I-\Psi/A_f,\qquad \widehat h=h-\chi/\sqrt{A_f},
$$
the estimates are
$$
 |\Psi|,|\chi|<0.472,\qquad
 \left|\widehat h_x-\frac{1+\eta^2}3\right|<1.66 A_f^{-3/2},
 \qquad |(J_f)_x|<0.77 A_f^{-2}.                                     \tag{10}
$$
For verification use $(Uv)_\phi=3v^2-2$, $(U^3)_\phi=6uv$. In the angle of $(\eta,\zeta)$ the amplitudes of $\chi$ and $\Psi-U^3/24$ are $|U|/3$ and $|U|/4$. Thus $|\chi_\phi|=|p^2-(1+\eta^2)/3|\le2/3$ and the angular derivative of $\chi$ is at most $2\sqrt2/3$. The three drift contributions to the constant for $\widehat h$ are at most $\sqrt2/3+2\sqrt2/3+\sqrt2/6$. Direct differentiation gives
$$
 A_f^2(J_f)_x=pU\left[-uv(\eta^2/3+\zeta^2/12)
                    +(u^2/2+3v^2/4)\eta\zeta\right],
$$
which proves the last bound by $|uv|,|\eta\zeta|\le1/2$.

The [analytic sign proof](FrozenSign.md) now gives (9). It uses the first time when the tangent is opposite to its limiting direction at the negative end. Up to this time the curvature is positive and its square obeys an integral inequality in the tangent angle. Thereafter a corrected transverse quantity stays above an explicit positive function of $h$. The proof also gives $h\to\infty$ and uses (10) to pass to the limit. Consequently $W_f/A_f\to-E$, since $\zeta\to0$ and $\eta<0$.

### Optional numerical refinement

Only for a tighter enclosure of the same constant, one can prove $-1.02<C_{\rm f}<-0.47$ as follows. Start at the point of (8) with $r=1/32$, which is a time translate of the same orbit. At a further time of $22$, the [enclosure checker](verify_unstable.py) proves
$$
                    h>11,\qquad -0.76<J_f<-0.73 .                     \tag{11}
$$
For reproducibility, run the file with Python and python-flint 0.9.0. Working at 160 bits, it evaluates (8) through degree 60. The tail in each coordinate is at most $8^{-60}/28$ by the coefficient estimates. The computation then uses 384 equal steps. If the initial ball vector is $z$ and the step size is $d$, it constructs a box $z+[-r_i,r_i]_{i=1}^4$ and checks $d\sup|\mathcal F_i|<r_i$ on it for every component of the field $\mathcal F$ in (7). By first exit this encloses the full step. Taylor coefficients are obtained by polynomial products in (7) and division by the new degree. Through degree 29 they are evaluated at the starting enclosure. The degree-30 coefficient over the full box, multiplied by $d^{30}$, encloses the Taylor remainder by the real Taylor theorem in each coordinate. The final comparisons use ball arithmetic directly. The terminal values are approximately $11.97621357$ and $-0.74593152$ respectively.

For the entire tail $A_f\ge h>11$ by monotonicity. Hence $\widehat h_x>0.28$ and $|\widehat h-h|<0.143$ by (10). In particular $h\to\infty$, $J_f$ converges, and its change after the verified point has absolute value at most
$$
             \frac{0.77}{0.28(11-2\cdot0.143)}<0.258 .
$$
Since $I-J_f\to0$, this proves the narrower enclosure. Also $W_f/A_f\to-E$, since $\zeta\to0$ and $\eta<0$.

## 4. Transverse drift on the oscillating return

Use outer coordinates
$$
  \varepsilon=R^{-2}=\delta^3,\quad \tau=(s-R)/R,\quad
  Y=X/R,\quad W=S/R^2,\quad w=|W|,\quad e=W/w,\quad
  \eta=Y\cdot e,\qquad\zeta=Y\cdot Je,\qquad I=\sqrt w\,\zeta.
$$
Where $w>0$, use $k/R=\sqrt w\,U(\phi)$, $k_s/R^2=w v(\phi)$. Write
$$
  \alpha=a\eta-b\zeta,\qquad\beta=b\eta+a\zeta,\qquad
               p=\mathcal D Y\cdot N=v\alpha+u\beta.
$$
With dots now meaning $\tau$ derivatives, the equations are
$$
 \dot Y=ue-vJe,\qquad \dot W=-pN,\qquad
 \dot w=-pv,\qquad \dot e=-(pu/w)Je,\qquad
 \dot\phi=\sqrt w/\varepsilon+Up/(2w).                                \tag{12}
$$
They follow by differentiating $W$, $k$ and $k_s$ in their phase coordinates. At $v=0$ the equation for $k_s$ gives the phase speed since $U''$ is then nonzero. At $s=R$, $k,k_s$ are positive by the incoming sign just established. Choose the phase there in $(-P/4,0)$ and continue it as a real lift.

We prove the following limits for $0<\tau<2/\gamma$, uniformly on compact subintervals,
$$
 \begin{aligned}
 Y&=(1-\gamma\tau)E+o(1),& W&=-w_0(\tau)E+o(1),&
                   w_0(\tau)&=(2\tau-\gamma\tau^2)/3,\\
 \varepsilon\phi&=\mathcal B(\tau)+o(1),&&&
               \mathcal B(\tau)&=\int_0^\tau\sqrt{w_0(t)}\,dt,\\
 I/\delta&=C_{\rm f}+B\,\mathcal M(\tau)+o(1),&&&
 \mathcal M(\tau)&=\int_0^\tau\frac{(1-\gamma t)^2}{3\sqrt{w_0(t)}}\,dt .
 \end{aligned}                                                        \tag{13}
$$
The first two field limits hold uniformly down to $\tau=0$. The nonvanishing of $w$ needed for the phase lift is part of the proof.

### Matching at small stress

Fix a large positive inner time $x_1$ and put $\tau_1=\delta^2 x_1$, $w_1=w(\tau_1)$. On $0\le x\le x_1$ the inner stress is uniformly bounded away from zero because $h>0$ in Section 3 and there is convergence on compact intervals. In particular the phase variation there is bounded for fixed $x_1$. The convergence also gives
$$
 \frac{w_1}{\delta^2}\to A_f(x_1),\qquad
 \frac{I(\tau_1)}{\delta}\to \frac{B_f(x_1)}{\sqrt{A_f(x_1)}},\qquad
 e(\tau_1)\to W_f(x_1)/A_f(x_1).
$$
Take $x_1$ so large that $w_1\ge H_0\delta^2$, $\eta(\tau_1)<-3/4$, $|\zeta(\tau_1)|\le d_0$ for large $R$, with $H_0$ sufficiently large and $d_0$ sufficiently small.

For $0<w\le1$ and $|Y|\le2$ use
$$
 \begin{aligned}
 P_1&=\tfrac16 U^3(\alpha\eta-\beta\zeta/2)
                 -\tfrac13 Uv(\beta\eta+\alpha\zeta/2)-wU,\qquad
 Q_1=-Uv\alpha/3-U^3\beta/6,\\
 I_c&=I-\varepsilon P_1/w,\qquad w_c=w-\varepsilon Q_1/\sqrt w .
 \end{aligned}
$$
The exact cancellation is
$$
 \sqrt w\,\dot I=p(u\eta-v\zeta/2)-wv
          =(P_1)_\phi+\tfrac13 b|Y|^2,\qquad
                   \dot w=(Q_1)_\phi-2\alpha/3 .                       \tag{14}
$$
Indeed $\dot\zeta=-v+\eta pu/w$, and the mean term in the first identity is $(\beta\eta-\alpha\zeta)/3$. By (12) the derivatives of $\eta,\zeta$ are $O(1/w)$. Thus uniformly
$$
 \left|\dot I_c-\frac{b|Y|^2}{3\sqrt w}\right|\le C\varepsilon/w^2,
 \qquad |\dot w_c+2\alpha/3|\le C\varepsilon/w^{3/2},
 \qquad |w_c/w-1|\le C\varepsilon/w^{3/2}.                             \tag{15}
$$

Take a small fixed $\tau_a>0$. On $[\tau_1,\tau_a]$ one has $3/4\le |Y|\le5/4$ and $w\le1$ by the bounds on $\dot Y,\dot W$. While $\eta<-1/2$ and $w\ge w_1/2$, (15) gives
$$
        \dot w_c\ge1/4,\qquad 0.9w\le w_c\le1.1 w,\qquad
        w\ge c(w_1+\tau-\tau_1),\qquad w\ge (0.9/1.1)w_1
$$
for sufficiently large $H_0,R$. In particular $\int_{\tau_1}^\tau w^{-1/2}\,dt\le C\sqrt{w(\tau)}$. Therefore (15) implies
$$
 |I|\le d_0\sqrt{w_1}+C\varepsilon/w_1+C b\sqrt w,\qquad
          |\zeta|\le C(d_0+H_0^{-3/2}+b).
$$
Together with $\eta^2+\zeta^2=|Y|^2$, these bounds exclude a first loss of either bootstrap condition. This proves the estimates on the full interval, with constants independent of $x_1$ once it is large enough and $R$ is large depending on $x_1$. In particular $I=O_{x_1}(\delta)$ there.

### Macroscopic limit and the signed matching term

On bounded intervals the fields $Y,W$ are uniformly Lipschitz. On any compact interval with positive limiting $w$, average (12). The means of $u,v,u^2,v^2,uv$ are $\gamma,0,1/3,2/3,0$, respectively. The zero-mean parts integrate to $O(\varepsilon)$ by a bounded periodic phase primitive divided by $\sqrt w$, using the last equation of (12) and bounded derivatives of all slow variables there. Since $\mathcal D\to\mathrm{Id}$, the limiting system is
$$
                 \dot Y=\gamma e,\qquad
                 \dot W=-(\mathrm{Id}+e\otimes e)Y/3 .
$$
At $\tau=0$ the limiting data are $E,0$. On $(0,\tau_a]$ the stress is positive by the bootstrap and $I\to0$ forces $e=-Y/|Y|$. This gives the first line of (13) on that interval. Uniqueness away from $w=0$ continues it up to every fixed $\tau_b<2/\gamma$, and compactness gives the uniform convergence. The lower bound near zero and this continuation show $w>0$ from $\tau_1$ to $\tau_b$. Since $\int_{\tau_1}^{\tau_b}\varepsilon/w\,dt=O_{x_1}(\varepsilon|\log\varepsilon|)$, the phase limit follows from (12).

Finally integrate (15), using the same correctors with enlarged constants on the fixed compact region reached away from zero. Uniformly on compact positive subintervals up to $\tau_b$,
$$
 \left|\frac{I(\tau)-I(\tau_1)}{\delta}
      -B\int_{\tau_1}^\tau\frac{|Y(t)|^2}{3\sqrt{w(t)}}\,dt\right|
     \le C\frac{\varepsilon}{\delta w_1}+ C_{\tau_b}\frac{\varepsilon}{\delta}.
$$
Indeed the small-stress error integrates to $O(\varepsilon/w_1)$ and the endpoint corrections obey the same estimate. For fixed $x_1$ the integral converges to $\mathcal M(\tau)$, since its contribution up to any small positive time $r$ is at most $C\sqrt r$ by the lower bound on $w$. The limsup of the first error is bounded by $C/A_f(x_1)$. Letting $x_1\to\infty$ and using (9) gives the last line of (13).

## 5. Exact closure at two inflections

Choose $0<\tau_-<1/\gamma<\tau_+<2/\gamma$. Since $\mathcal M$ is positive and increasing here, choose $0<B_-<B_+$ such that
$$
              B_-\mathcal M(\tau_+)<-C_{\rm f}<B_+\mathcal M(\tau_-) .
$$
This fixes the compact interval used from the start. Choose $0<r_-<r_+$ with
$$
             r_-^2\mathcal B(\tau_+)<P/2<r_+^2\mathcal B(\tau_-).
$$
For each sufficiently large integer $m$ use the parameter box
$$
 B_-\le B\le B_+,\qquad r_-\sqrt m\le R\le r_+\sqrt m,\qquad
                       \tau_-\le\tau\le\tau_+ .
$$
At $s_*=R(1+\tau)$ the three continuous functions
$$
           I/\delta,\qquad \phi-P/4-mP/2,\qquad \eta
$$
have strictly negative and positive signs on the respective lower and upper faces. This follows from (9), (13) and $\eta=\gamma\tau-1+o(1)$. Uniformity on these faces follows by applying the compactness arguments to any sequence of parameters in the box with growing $m$, since $R$ then tends to infinity and $B$ stays in a fixed compact subinterval of the positive axis. The phase is continuous in the parameters by its initial branch at $R$ and the nonvanishing of stress thereafter. Thus the three functions have a common zero. For instance, subtract their vector from the parameter vector and project coordinatewise onto the box. A Brouwer fixed point cannot be on a face by the strict signs and solves the system.

At a common zero, $w>0$, $\eta=\zeta=0$ and $U=0$. Therefore $X=0$ and $k=F=G=0$ at $s_*$ as well as at zero. The involution
$$
        (k,v_0,F,G)\longmapsto(-k,v_0,-F,-G)
$$
reverses (2) at the **same** $b$. Uniqueness about each fixed point implies that $k$ is odd, $T$ is even and $X$ is odd about both $0$ and $s_*$. Thus $X$ closes smoothly with period $L=2s_*$, with central symmetry and total signed curvature zero. This gives an expanding and rotating free-elastic flow by
$$
        X(t,s)=(1+4at)^{1/4}\exp\!\left(\frac{b}{4a}\log(1+4at)\,J\right) X(s).
$$
Indeed its normal velocity is the negative of the rescaled elastic force. Tangential velocity only changes parametrization.

The initial radial arc does not meet zero again because $T\cdot E>1/2$. On the return (13) excludes zero outside a small fixed neighborhood of $\tau=1/\gamma$. In that neighborhood $w$ is bounded below and $|Y|$ can be made small, so
$$
                    \dot\eta=u(1-\zeta p/w)\ge u/2 .
$$
The phase is strictly increasing there by (12), hence $\eta$ is strictly increasing and vanishes only at the terminal time. By symmetry the two visits to zero are the only ones per period. At $s_*$, $v=(-1)^{m+1}$, $T=-vJe$ and $e\to-E$, giving the transverse crossing and limiting angle. In particular the period is primitive, since a shorter period would repeat both the position and tangent at zero.

One can detect the lack of mirror symmetry at a single inflection. By (2), $F_s=-b$ there, independently of the location of the center. If a reflection takes the arclength coordinate $s$ to $J_0(s)=e s+d$ with $e=\pm1$, signed curvature transforms by $k(J_0(s))=-e k(s)$. Thus $F(J_0(s))=-e F(s)$, and differentiating gives $F_s(J_0(s))=-F_s(s)$. The common value $-b$ at both inflections would have to be zero.

There is also a direct geometric proof covering a reflection of the image. A reflected solution satisfies the same equation with $b$ replaced by $-b$ and possibly with a translated center. The geometric normal velocity is unchanged by arclength reversal. Thus any such symmetry would make an infinitesimal rotation with angular coefficient $2b\ne0$ about some point tangent everywhere to the curve. The squared distance from that point would be constant by differentiation, forcing a circle. Even a reflection preserving just the image would give the same contradiction on a regular arc and hence everywhere by analyticity of (2). Indeed on a compact analytic immersion each point has finitely many preimages and near it only finitely many analytic arcs occur, so a reflected open arc in the image must agree locally with one of them.

By Section 2 the initial zero is simple and there are no other zeros up to $R$. On the return every passage through a zero of $U$ has $\dot\phi=\sqrt w/\varepsilon>0$ by (12). All such curvature zeros are simple since $|v|=1$. From the starting phase in $(-P/4,0)$ to the terminal phase $P/4+mP/2$ there are exactly $m$ interior zeros, as no zero level can be crossed backwards. Thus the two centers and the two sets of interior zeros give $n=2m+2$ simple zeros. This covers every sufficiently large even number.

## 6. Limits of the closed family

Equations (6) and (13) give
$$
 \tau\to1/\gamma,\qquad A/R\to1/\sqrt{3\gamma},\qquad
 B\to-C_{\rm f}/\mathcal M(1/\gamma),\qquad
 mP/(2R^2)\to\mathcal B(1/\gamma).
$$
The maximum of $w_0$ is $1/(3\gamma)$, attained at $1/\gamma$. In particular the slow picture, after central continuation, consists of a diameter at speed one and the same diameter back at speed $\gamma$. Substitution of $x=1-\gamma t$ gives
$$
 \mathcal M(1/\gamma)=\frac{\pi}{4\sqrt{3\gamma}},\qquad
 \mathcal B(1/\gamma)=\frac{\pi}{4\gamma\sqrt{3\gamma}}.
$$
Since $a\to1$, $b=B R^{-2/3}$, $L=2R(1+\tau)$ and $n=2m+2$, these limits give (1). The different inflection counts on primitive periods distinguish the similarity classes.

The count here includes all inflections on the closed curve. The [classification near minimum length](NearMinimumClassification.md) uses a label counting only the zeros on the oscillating part.

## 7. A formal proof with four shooting parameters

The Lean theorem [rotating_expanders](../../SolitonClassification/Spiral/RotatingExpanders.lean) gives the family, both signs of rotation, (1), and a reparametrization with purely normal velocity for all forward times. It also separates different counts by a stronger criterion. After any similarity the two images have at most finitely many common points. Indeed an infinite intersection gives an arclength correspondence by analytic continuation. Minimality of the periods then gives a bijection of inflections, counted on the parameter circles even at self-intersections.

**Four parameters.** The [shooting proof](../../SolitonClassification/Spiral/RotatingExistence.lean) works first with dilation coefficient one. Write $\beta_0$ for the angular coefficient in this gauge and $R$ for the arclength at departure. The four variables are $k_s(0)$, $\beta_0 R^{2/3}$, $R^{1/3}$ and terminal slow time. The first exit separates the two slope faces. Only on the set satisfying the departure condition do we need the continuous terminal projections and lifted phase. Their face signs give a common zero without a continuous choice of initial slope. At the end, put $\lambda=(1+\beta_0^2)^{-1/8}$ and replace $X(s)$ by $X(\lambda s)/\lambda$. The generator becomes $\lambda^4(1,\beta_0)$ as required.

**A shorter positivity test.** On fixed compact intervals, $k/\beta_0$ and its derivative converge to the sine integral in Section 2 and its derivative. For the [initial slope](../../SolitonClassification/Spiral/InitialSlope.lean), an error of size at least $\epsilon$ in the scaled slope forces an error of at least $\epsilon r^3/2$ in the scaled curvature at any sufficiently large fixed $s=r^3$, for large enough shooting index. This contradicts the uniform $O(r)$ bound. Continuous dependence now gives positivity away from zero and positive derivative near zero.

For the [entire remaining arc](../../SolitonClassification/Spiral/PositiveTail.lean) put $d=r^{-4}$, $h=\beta_0d$, $y=(k/r-h,k_s/r^2,F/r^3)$, $u=\sum_i y_i$ and $Z=\sum_{i<j}(y_i-y_j)^2$. In time $3r^4/4$ the equations are
$$ y'_1=y_2-dy_1/3+dh,\qquad y'_2=y_3-(y_1+h)^3/2-2dy_2/3,\qquad y'_3=y_1+(G/r^3-1)(y_1+h)-dy_3. $$
The shift cancels the constant term in the third equation. The cyclic linear part gives $(u^2)'=2u^2$ and $Z'=-Z$. In the small departure strip the loss in the first bound and the increase in the second are each at most $10^{-4}(u^2+Z+h^2)$ by direct multiplication. Thus the [two quadratic estimates](../../SolitonClassification/Spiral/ShiftedEnergy.lean) read
$$ P_+=u^2-Z/10-h^2/100,\qquad P_-=Z-u^2/10-h^2/100,\qquad P'_+\ge 2P_+/3,\quad P'_-\le-2P_-/3. $$
At a fixed starting radius $P_-=O(\beta_0^2)$. Exponential decay gives $P_-\le h^2/100$ beyond a fixed larger radius, since $r^8\exp(-r^4/2)\to0$. If $k\le0$ there, then $y_1\le-h$ and the bound on $Z$ forces $u<0$ and $P_+>0$. The latter inequality prevents $u$ from changing sign, contradicting the positive terminal sum.

**A regular transverse integral.** On the return use the transverse projection of $(1+\beta_0J)Y$ in place of that of $Y$. In the notation of (13) this adds $-B(1-\gamma\tau)\sqrt{w_0(\tau)}$ to the limiting scaled displacement. The identity
$$ \mathcal M(\tau)-(1-\gamma\tau)\sqrt{w_0(\tau)}=\gamma\mathcal B(\tau) $$
follows by differentiation and the value at zero. The transformed displacement and the original one agree at the limiting center time. In Lean the [corrected drift](../../SolitonClassification/Spiral/TransverseDrift.lean) gives the regular integral directly. The sign of the incoming offset follows from the [analytic bound](../../SolitonClassification/IncomingSign.lean) on the limiting orbit. The optional interval refinement (11) is outside the formal proof.
