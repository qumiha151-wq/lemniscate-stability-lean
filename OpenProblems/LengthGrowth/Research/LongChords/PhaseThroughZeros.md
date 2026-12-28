# A phase inequality allowing zero stress

Let a sequence of smooth closed planar free elastic flows be defined on a common interval of physical time $[0,T_0]$. Use arclength $s$, signed curvature $k$, unit tangent $T$, left normal $N$, bending $E=\tfrac12\int k^2\,ds$, and force $F=k_{ss}+k^3/2$. Write
$$
 \epsilon=K_j^{-2},\quad \sigma=s/K_j,\quad X=X_{\rm phys}/K_j,\quad
 u=k/K_j,\quad p=k_s/K_j^2,\quad e=u^2/2,\quad f=F/K_j,
 \quad W=eT+pN,\quad S=|W|
$$
with $K_j\to\infty$. Subscripts $j$ are suppressed where no confusion arises. We assume on the entire slab
$$
 c\le L_j/K_j\le C,\qquad c\le E_j/K_j^3,\qquad S\le C,                 \tag{1}
$$
for fixed $0<c<C$. There is **no positive lower bound for $S$**. The additional hypothesis for the phase inequality is a bound on the loss at small stress,
$$
 \sup_j\int_0^{T_0}\int \frac{f^2}{\sqrt S}\,d\sigma\,dt <\infty .        \tag{2}
$$
The quotient can be defined by monotone regularization of the denominator. This permits, for instance, a linear spatial zero of stress with bounded force. It is not known here that a uniform bound (2) holds for all rescaled sequences satisfying (1). We give a weaker sufficient condition directly on the limit below.

Use the normalized bending coordinate $y\in\mathbb R/\mathbb Z$ and the clock $\tau$ of [the positive-stress phase argument](MacroscopicPhase.md). We prove that after spatial translations and subsequence extraction the rescaled positions converge in $C_\tau L^1_y$ to a family of spatial BV curves $X$. The energies $E_j/K_j^3$ converge uniformly in this clock to a positive $m$. Let $Z$ denote the density of the absolutely continuous part of the spatial derivative of $X$. Then
$$
    \mathcal P(\tau)=\int\sqrt{m|Z|}\,dy
     \quad\text{is nonincreasing.}                   \tag{3}
$$
At times where physical time advances, $\mathcal P=m\int S^{-1/2}\,dy$ almost everywhere, where $S$ is the magnitude of the recovered stress. On sequences of slices of bounded $\int f^2 d\sigma$ converging in the clock, the actual normalized phase $b\int\sqrt S\,d\sigma$ converges to the spatial formula at the limiting slice. Here $b$ is the mean of $U^2/2$ on the orbit $U''=-U^3/2$, $U(0)=\sqrt2$, $U'(0)=0$.

The integer degree of the fast oscillator is not used in this theorem. The proof allows intervals carrying length but vanishing bending mass to collapse to points in $y$. They may create jumps in $X$. Neither a choice of values at the jumps nor a rule for continuing the oscillator through a stress zero is needed.

## 1. Compactness and recovered stress

Set $d_j=\int f^2\,d\sigma$, $\Delta_j=T_0+\int_0^{T_0} d_j\,dt$ and
$$
   \tau=\Delta_j^{-1}\left(t+\int_0^t d_j\,dt\right),\quad
   \alpha_j=dt/d\tau,\quad m_j=\int(e+\epsilon^2)\,d\sigma,\quad
   g=\frac{d\sigma}{dy}=\frac{m_j}{e+\epsilon^2}.
$$
The energy law gives $\Delta_j\le C_1$, $\alpha_j d_j=\Delta_j-\alpha_j$. In particular $m_j$ stays bounded above and below and has uniformly bounded derivative in $\tau$. Write $\widehat d_j=\alpha_j d_j$. We choose the spatial translation of $y$ as in [the exact coordinate identities](MacroscopicPhase.md), so the flux has mean zero. Those identities, which are algebraic and use only $e+\epsilon^2>0$, give
$$
 \begin{aligned}
  (X_j)_y &=gT,\\
  (X_j)_\tau&=q_j(X_j)_y+R_j+\epsilon\partial_y P_j,\\
  R_j&=-\alpha_j g((3e+\epsilon^2)N+2pT)f/m_j,\quad
  P_j=\alpha_j uTf/m_j,\\
  m_j'&=-\widehat d_j+O(\epsilon),\\
  m_j(q_j)_y&=\nu_{j,\tau}-\widehat d_j\,dy+O_{L^1_y}(\epsilon),
   \qquad \nu_{j,\tau}=\alpha_j g f^2\,dy .                            \tag{4}
 \end{aligned}
$$
Here $m_j'$ denotes a clock derivative and the errors are uniform in that clock. In particular $q_j$ is bounded in $L^\infty_\tau BV_y$ and in supremum norm. The other two fields $R_j,P_j$ are bounded in $L^\infty_\tau L^1_y$, using $\int g\,dy\le C$ and $g\ge c_1>0$. Fix the mean position at the initial time by a constant translation. From (4) we have uniform spatial BV and $L^\infty$ bounds. Smoothing at radius $\eta$ costs $O(\eta)$ in $L^1$ by BV, with bounded time derivatives in $L^1$ at fixed $\eta$. Compactness gives $X_j\to X$ uniformly in time in $L^1$ and $m_j\to m$ uniformly. Pass also to limits $\alpha_j\rightharpoonup^*\alpha$, $\Delta_j\to\Delta$ and $\nu_{j,\tau}\,d\tau\rightharpoonup\nu$. Write $B=\{\tau:\alpha(\tau)>0\}$.

We describe the limit on any sequence of time slices with $d_j\le D_0<\infty$. In $\sigma$ we have $W_\sigma=fN$, hence a uniform square-root modulus. We claim that $W_j$ is also asymptotically equicontinuous in $y$. On an arc with $S\ge\lambda>0$, each full $\sigma$ interval of length $\epsilon$ carries at least $c_\lambda\epsilon$ bending. Indeed in $z=\sigma/\epsilon$, $u_z=p$, $|p|\le C$ and $u^4/4+p^2\ge\lambda^2$ imply a positive lower bound for $\int_0^1 u^2 dz$ on every such interval. If $u$ stayed uniformly small, $p$ would keep a fixed sign and magnitude bounded below, a contradiction. This gives
$$
             |I|_\sigma\le C_\lambda(|I|_y+\epsilon)
                    \quad\text{on every arc where }S\ge\lambda .
$$
A change in $W$ by a fixed amount contains a subarc with such a lower bound on $S$ and a fixed nonzero change of $W$, by taking an endpoint of larger magnitude and stopping at a small prescribed change. This proves the claim.

Take a uniform subsequential limit $W$ in $y$, and put $S=|W|$. Its zero set has zero Lebesgue measure. Indeed the $y$-mass of $\{S_j\le\lambda\}$ is at most $C_1(\lambda+\epsilon^2)$ by the coordinate definition. On each compact interval of $S>0$,
$$
             d_y X=m W/S^2\,dy.                                       \tag{5}
$$
This follows by integrating $T=eW/S^2-pJW/S^2$, where $J$ is the positive quarter rotation, and using $p=\epsilon u_\sigma$ with one integration by parts. The error in each primitive is $O_\lambda(\epsilon(1+\sqrt{D_0}))$. Equation (5) determines the continuous $W$ uniquely, by inversion of the density $Z$ almost everywhere. The singular part of $d_yX$ is carried on $\{S=0\}$. The same local averaging as in Section 4 of [Macroscopic phase](MacroscopicPhase.md) gives the claimed convergence of $b\int\sqrt{S_j}\,d\sigma$. To remove the cutoff near zero, its contribution before the limit is $O(\sqrt\lambda)$, and in the limit $\int_{\{0<S<\lambda\}}m/\sqrt S\,dy\le\sqrt\lambda\int |Z|\,dy$.

For almost every $\tau\in B$ there is a subsequence of slices with $\alpha_j(\tau)$ bounded below, so $d_j$ is bounded there. Off $B$ we set $W=0$. As in the positive-stress proof, uniqueness on convergent slices and weak-star convergence on $B^c$ yield
$$
              \int\alpha_j\sup_y|W_j-W|^2\,d\tau\to0 .                \tag{6}
$$
The continuous representative on $B$ is measurable, for instance by first recovering it almost everywhere from $Z$ and then taking limits of spatial smoothings.

## 2. The absolutely continuous velocity

Take the marked measures $\Lambda_j=\alpha_j g\,dy\,d\tau$ with marks $(u,p,T)$ as in [Macroscopic phase](MacroscopicPhase.md), and extract weak limits
$$
             \Lambda_j\rightharpoonup\Lambda,\qquad
             f_j\Lambda_j\rightharpoonup F_*\Lambda .
$$
All marks are in a fixed compact set, the time marginal is bounded by $C\alpha\,d\tau$ in the limit, and the projection of $F_*^2\Lambda$ is bounded by $\nu$. This follows by testing the variational formula for a square. In view of (6), the limiting marks satisfy $eT+pN=W(y,\tau)$. Approximation of $W$ in $L^1_\tau C_y$ is legitimate by the time marginal bound. On $B^c$ the marked measure vanishes. On $B$ it may have singular spatial mass, but such mass is confined to $S=0$.

Here are the details on $S>0$. As in Section 4 of the preceding proof, testing the fast spatial derivative and disintegrating gives the invariant probability $\pi$ on each nonzero oscillator oval. In that calculation $\epsilon\partial_\sigma$ on a smooth test of $y$ contributes only $O(\epsilon)$ since $dy/d\sigma=(e+\epsilon^2)/m_j$ is bounded. The projection of $e\Lambda$ is $\alpha m\,dy\,d\tau$. Since the conditional mean of $e$ is $bS$, the projected density of $\Lambda$ on $S>0$ is $\alpha g_*$ with $g_*=m/(bS)$. In particular no positive spatial density is needed on the zero set.

The cubic curvature test of that same section gives, writing brackets for $\pi$-means,
$$
 \langle(3eN+2pT)F_*\rangle=3bS\langle NF_*\rangle
                       \qquad\text{on }S>0.                           \tag{7}
$$
For this test the limiting angular identity before division by $S^2$ has bounded polynomial coefficients in $u,p$. Its terms at zero stress vanish. The errors in passing to it involve only the upper bounds for $u,p,\widehat d_j,m_j,1/m_j,\int g$ and $1/g$. In particular the term with a fast derivative of the time gauge uses $V\partial_\sigma\varphi=(m_j q_j/\alpha_j-pf+\epsilon u\partial_\sigma f)\varphi_y/m_j$ for the tangential speed $V$ and a spatial test $\varphi$. One integration by parts on $\partial_\sigma f$ is uniform because $\epsilon\partial_\sigma u=p$, and $\epsilon\partial_\sigma^2\varphi$ is bounded. Thus the angular identity holds as a measure, followed by disintegration and division only at positive stress. The angular inversion proving (7) is unchanged.

The identity $\alpha_j\partial_y W_j=\alpha_j gfN$ and (6) show that $W$ has a spatial BV derivative for almost every time in $B$. On positive stress $W_y=g_*\langle NF_*\rangle$. The derivative of a continuous BV function gives no mass to any of its level sets, componentwise, by the one-dimensional coarea formula (each superlevel perimeter is supported on the corresponding level). Thus $W$ is absolutely continuous in space there. Write $\xi=W/S$ on this open set. Orthogonal projection onto the radial and transverse components of $N$, using $\langle (N\cdot\xi)^2\rangle=2/3$ and $\langle (N\cdot J\xi)^2\rangle=1/3$, gives
$$
 \nu\ \ge\ \frac{\alpha}{g_*}
       \left(\tfrac32 S_y^2+3S^2|\xi_y|^2\right)\,dy\,d\tau.            \tag{8}
$$
The projected force in (4) is zero on the singular part of $\Lambda$ by its factor $3eN+2pT$. Hence $R_j\,dy\,d\tau$ converges weakly as a measure to $R\,dy\,d\tau$, where
$$
           R=-3\alpha W_y/g_*\quad\text{on }B,\qquad R=0\text{ on }B^c.
$$
It belongs to $L^2$, by (8) and the upper stress bound.

The only weighted hypothesis needed after passage to the limit is
$$
     \int_B\alpha\int S^{1/2}|W_y|^2\,dy\,d\tau<\infty.                \tag{9}
$$
It follows from (2) by first using continuous bounded weights $(S+\delta)^{-1/2}$ in the marked square lower bound for $F_*^2$ (here $S$ is a continuous function of the marks), then using the same orthogonal projection and monotone convergence. Thus one can replace (2) by (9), with no cost for force components lost in the projection.

We record a test extension for the weak convergence of $R_j$. On any interval $I$ of the $y$ circle,
$$
        \int_I \alpha_j g S_j^2\,dy\le C_2(|I|+\epsilon).
$$
Indeed $e^2g\le C_2$ and
$\int_I gp^2\,dy=\epsilon[up]_{\partial I}+\int_I g(2e^2-\epsilon uf)\,dy$ by the spatial equations. Multiply by $\alpha_j$ and use $\alpha_j\sqrt{d_j}\le C_2$. Cauchy–Schwarz now gives $\int_I|R_j|\,dy\le C_2\sqrt{|I|+\epsilon}$ uniformly in time, including the term $\epsilon^2 g f$. Consequently, against uniformly bounded test functions with spatial variation bounded uniformly in time, spatial smoothing at scale $\eta$ costs $O(\sqrt{\eta+\epsilon})$ in this pairing. Indeed the translation difference is bounded by the variation on an interval of that length, and one interchanges the spatial integrations. This proves passage to the limit even for such tests converging in space-time $L^1$ to a bounded test of the same kind. For fixed smoothing scale the convergence of tests is in $L^1_\tau C_y$, and continuous time approximation suffices by the uniform time marginal bound.

## 3. A bounded phase density and the transport contribution

Fix $k_0>0$ and write
$$
       G(v)=\frac{\sqrt v}{1+k_0\sqrt v},\quad
       H(v)=G(v)+vG'(v),\quad v\ge0,\qquad H(0)=0.
$$
Then $H$ is increasing and subadditive. Indeed $H'=(3+k_0\sqrt v)/(4\sqrt v(1+k_0\sqrt v)^3)>0$ and $H(v)/\sqrt v$ is decreasing. Two more useful identities are
$$
 \begin{split}
     vG'-G-2v^2G''&=-k_0^2G^3,\\
     2vG'-G&=-k_0G^2 .
 \end{split}                                                         \tag{10}
$$
[Lean verification](../../LengthGrowth/ActualFlow/PhaseCap.lean).

For a spatial window of length $h$ put
$$
 U_h(y)=\frac{X(y+h/2)-X(y-h/2)}{mh}.
$$
Initially apply this to the finite curves, with $m_j,X_j$. For the chain rule use the smooth function $\Phi(z)=G(\sqrt{|z|^2+\delta^2})$, $0<\delta\le1$. Its value and $\Phi(z)+D\Phi(z)\cdot z$ differ uniformly from $G(|z|),H(|z|)$ by at most $C\sqrt\delta$. To check this, $G,H$ are uniformly Hölder of order one half, and $\delta^2 G'(r)/r\le\sqrt\delta/2$ for $r\ge\delta$. Write $[\,\cdot\,]$ for averaging over $\eta<h<h_0<1/8$ with probability measure $dh/(h\log(h_0/\eta))$. Put $l=\log(h_0/\eta)$.

Differentiate $m_j\int\Phi(U_h)\,dy$ in the clock. The constant part of $m_j(q_j)_y$ in (4), combined with the derivative of $m_j$, gives $-\widehat d_j h\partial_h\int\Phi(U_h)\,dy$ up to the $O(\epsilon)$ mass errors. Thus its scale average is $O(1/l)$. For clarity, at fixed $\eta,\delta$ all $O(\epsilon)$ errors below tend to zero before either of these parameters is sent to zero.

The contribution of $\nu_{j,\tau}$ to the scale average can be written as the integral of
$$
 \begin{aligned}
  K_j(w)={}&\left[-\Phi(U_h(w+h/2))-\Phi(U_h(w-h/2))\right.\\
    &\left.\quad+\int_0^1(\Phi+D\Phi\cdot U_h)(w+(v-1/2)h)\,dv\right]      \tag{11}
 \end{aligned}
$$
against $\nu_{j,\tau}$, up to $O(1/l)$. In (11) the integrand denotes $\Phi(U_h)+D\Phi(U_h)\cdot U_h$ at the indicated point. Indeed the centered difference of $q_j(X_j)_y$ is the average of the two $q_j$ values times the derivative of the centered chord, plus the difference quotient of $q_j$ times the average endpoint derivative. Integrate the first term by parts in $y$. For the second use $\partial_h(hU_h)$ for the average endpoint derivative divided by $m_j$, and integrate the $h$ derivative by parts as in (14) of [Macroscopic phase](MacroscopicPhase.md). The two endpoint contributions then each have coefficient minus one. The boundary terms in $h$ are bounded by $C_{k_0}/l$ since $\Phi$ is bounded, even for arbitrarily long chords per unit bending mass.

There is a uniform pointwise upper bound
$$
                    K_j(w)\le C_{k_0}(\sqrt\delta+1/l).               \tag{12}
$$
To see it, split the crossing chord at $w$ into lengths $vh$ and $(1-v)h$ in the $y$ parameter. By monotonicity and subadditivity of $H$, its cost is bounded by the sum of $H$ applied to $v$ and $1-v$ times the respective one-sided chord rates. Under logarithmic averaging replace $vh$ by $h$ in the argument of the first rate, with error at most $2\|H\|_\infty|\log v|/l$, and similarly for the other. Now use
$$
                     \int_0^1 H(vx)\,dv=G(x) ,
$$
by differentiating $vG(vx)$. These two integrals cancel the endpoint costs in (11). This is the reason for keeping the entire family of scales until the transport estimate is complete.

## 4. Keeping the local loss through possible spatial jumps

The estimate (12) alone loses the negative term needed to pay for the regular velocity. We give details of how to keep the requisite part. Include two more compact marks in the measures of Section 2 and in the square measures $f_j^2\Lambda_j$. They are $x=X_j(w,\tau)$ and $a=\alpha_j(\tau)$. Pass to simultaneous weak limits on the enlarged space, writing $\widetilde\nu$ for the marked square limit. The enlarged limit of $\Lambda_j$ gives no mass to $a=0$, since its mass where $a\le t$ is bounded by $Ct$. Consequently the projection of
$\widetilde\nu|_{\{a>0\}}$ dominates the projection of $F_*^2\Lambda$. Indeed the variational lower bound for the square applies on the enlarged space. The limiting linear density is square-integrable there, and its conditional expectation on forgetting the two extra marks is $F_*$. Apply Jensen's inequality.

In (11) replace $X_j(w)$ in the two one-sided chords by a free $x$, leaving the crossing term unchanged. The estimate (12) is still valid since the two displacement vectors split at *any* intermediate position. At fixed $\eta,\delta$, the resulting kernels converge uniformly to the continuous kernel $K(w,\tau,x)$ obtained using $X,m$. For the endpoint terms use the scale integral and the uniform-in-time $L^1_y$ convergence, with the change of variable $z=w\pm h$. In the crossing term one can first integrate in $v$, changing variables to $z=w+vh$ or $w-(1-v)h$ for the two positions. In all cases the resulting error is bounded by $C_{\eta,\delta,k_0}$ times the uniform $L^1$ error and the uniform mass error. Approximation of the limit by continuous functions in $C_\tau L^1_y$ gives continuity. In particular weak convergence on the marked space applies after testing in time.

At almost every time in $B$, and at $S(w,\tau)>0$, the part with $a>0$ is supported on $x=X(w,\tau)$, using the local continuous representative from (5). To check this, every point of the support with $a>0$ is approximable by points from the finite marked measures with $\alpha_j$ bounded below. Hence their slice losses are bounded. Section 1 gives uniform convergence of their stresses along a subsequence and identifies the unique limit from $X(\tau)$. The positive-stress interval bound there gives local uniform convergence of the positions near $w$. Null sets of times can be discarded by the bounded time marginal.

Now send $\eta\downarrow0$. On this part of the marked space $K$ tends to
$$
           D\Phi(Z/m)\cdot Z/m-\Phi(Z/m).
$$
Indeed $X$ is locally $C^1$ there and logarithmic averaging preserves a limit at zero. On all remaining parts use (12). The kernels are bounded at fixed $k_0$, uniformly in the two small parameters. The displayed coefficient is nonpositive since for $v>0$, $vG'(v)\le G(v)/2$. Thus in an upper bound we may keep just the density on the right of (8) as the loss measure multiplying this coefficient. This argument does not require any alignment of the jump values with concentrations of $f_j^2$.

The last term of the position equation (4) contributes $o(1)$ as $j\to\infty$ at fixed $\eta,\delta$ after scale averaging. Indeed integrate once by parts in $y$ and use
$|\partial_y U_h|\le C_\eta(g(y+h/2)+g(y-h/2))$. At equal endpoints use $\int g|P_j|\,dy\le C$, and at opposite endpoints integrate first in the offset $h$, using $\int g\,dy\le C$ and $\int|P_j|\,dy\le C$. For the $R_j$ term use the test extension at the end of Section 2, since at fixed $h,\delta$ the translated gradients of $\Phi$ at the chords have uniformly bounded spatial variation and converge in $L^1$. Dominated convergence over the fixed scale interval gives the scale average of
$$
   J_h=\int R(y)\cdot
       \frac{D\Phi(U_h(y-h/2))-D\Phi(U_h(y+h/2))}{h}\,dy.              \tag{13}
$$

## 5. The effect of short return chords

We prove that on $B$ the averages of (13) converge in $L^1_\tau$ as $\eta\downarrow0$ to
$$
                 -\int_{\{S>0\}} R\cdot\partial_y D\Phi(Z/m)\,dy.      \tag{14}
$$
On the other times (13) is zero. We prove convergence after averaging over $r<h<2r$ with $dh/(h\log 2)$. This suffices by decomposing the logarithmic average into such pieces and a final interval of bounded logarithmic length at the *upper* end. All constants in this section may depend on $k_0,\delta$. We use
$$
           |D\Phi(z)|\le C/(1+|z|),\qquad
           |D^2\Phi(z)|\le C/(1+|z|^2).
$$
Fix a time in $B$ with finite spatial integral in (9). Partition the parameter circle into cells of length between $r$ and $2r$, enlarging each by $2r$ on either side to an interval $I$. These intervals have bounded overlap. Put $D_I=\int_I\sqrt S\,|W_y|^2$ and $s_I=\max_I S$.

If the oscillation of $W$ on $I$ is at most $s_I/8$, the stress is comparable to $s_I$ and all directions lie in a fixed small cone. By (5) the two chord rates and the entire segment between them have norm at least $c/s_I$, and the two rates differ by at most $C s_I^{-2}\operatorname{osc}_I W$. The gradient difference in (13) is bounded by $C\operatorname{osc}_I W$. Since
$$
   \operatorname{osc}_I W\le C s_I^{-1/4}\sqrt{rD_I},
   \qquad \int_I|R|\le C\alpha s_I^{3/4}\sqrt{rD_I},
$$
the absolute contribution of the cell is at most $C\alpha\sqrt{s_I}D_I$.

On every other cell one has
$$
                 s_I\le A=C_0(rD_I)^{2/5}.                            \tag{15}
$$
Indeed the oscillation of $S^{5/4}$ is bounded by $C\sqrt{rD_I}$. If $\min_I S<s_I/2$ this gives (15) immediately. Otherwise use the preceding oscillation estimate for $W$ and the failure of the small oscillation condition. In cells covered by (15) cancellations can make chords arbitrarily short. We need the following local bound for every fixed $x\in\mathbb R^2$ and $\lambda>0$,
$$
          \int_I S\,{\bf 1}_{|X-x|\le\lambda r}\,dy
                         \le C\lambda r A^2.                           \tag{16}
$$
Choose a smooth convex radial function $F$ equal to $|z|^2/2$ up to radius $\lambda r$ and with gradient bounded by $2\lambda r$ (smoothly level off its radial derivative). On each component of $I\cap\{S>0\}$ integrate $SW\cdot\partial_y\nabla F(X-x)$ by parts. By (5) the integrand is nonnegative and equals $mS$ inside the ball. At internal endpoints the boundary terms vanish because $SW=0$. The two exterior boundary terms are bounded by $C\lambda r A^2$. The remaining integral costs at most
$$
       C\lambda r\int_I S|W_y|
           \le C\lambda r A^{3/4}\sqrt{rD_I}\le C'\lambda r A^2.
$$
This proves (16), including infinitely many components by summation. The upper bound $A$ in (15), which may exceed the actual maximum, is used in the last inequality.

Summing (16) over dyadic distance shells and using the decay of $D\Phi$ gives
$$
     \int_I S(y)\sup_{r\le h\le2r}
       \left|D\Phi\left(\frac{X(y)-x}{mh}\right)\right|^2dy
                  \le Cr A^2.                                        \tag{17}
$$
For each of the two terms of (13) integrate absolute values with respect to $dy\,dh/h$ on the cell and scale range. Change variables from $h$ to $z=y\pm h$. For each fixed $z\in I$ apply (17) with $x=X(z)$ and use $|R|\le C\alpha S|W_y|$. Cauchy–Schwarz with the weight of $D_I$ leaves the weight $S^{3/2}\le A^{1/2}S$ in (17). Thus, including the difference quotient, each term costs at most
$$
      \frac{C\alpha}{r^2}\,|I|\,\sqrt{D_I}\sqrt{rA^{5/2}}
                       \le C'\alpha D_I.                              \tag{18}
$$
A bound for a single prescribed chord length is not used.

The sum of (18) goes to zero at this time since the corresponding intervals lie in $\{S\le C(rD_{\mathbb T})^{2/5}\}$ and have bounded overlap. For the small oscillation cells the contribution near $S=0$ is uniformly negligible by their bound. On compact subintervals of $S>0$, $Z$ is $H^1$ and continuous. The difference of the two one-sided averages of $Z/m$ divided by $h$ converges in local $L^2$ to $-\partial_y(Z/m)$, by translation continuity applied to its derivative. The chain rule with the uniformly converging averages gives (14) there. A cutoff supported on $S>\lambda/2$, equal to one for $S\ge\lambda$, gives the full result on sending $\lambda$ to zero, since the limiting integrand is bounded by $C\alpha S|W_y|^2$. The dyadic averages are bounded by $C\alpha D_{\mathbb T}$, which is integrable by (9). This proves the asserted convergence in time.

## 6. A quantitative inequality on every time interval

Define for every clock time
$$
       \mathcal P_{k_0}=m\int G(|Z|/m)\,dy.
$$
The density is that of the spatial BV derivative at this time. In particular it is defined even at exceptional times by differentiation of measures. Integrate the finite scale identity between any two fixed clock times $t_1<t_2$. All weak limits above allow this time cutoff by their bounded time marginals. At each endpoint, first $j\to\infty$ works at fixed scales by the uniform-in-time $L^1$ convergence. Then send $\eta\downarrow0$, by almost everywhere differentiation of the spatial measure and boundedness of $\Phi$. Finally send $\delta\downarrow0$. The endpoint expressions converge to $\mathcal P_{k_0}$ and the errors in (12) disappear. In the regular contributions on $B$ we have $v=|Z|/m=1/S\ge1/C$. The Hessian bound there is uniform as $\delta\downarrow0$, so the same integrable bound $C_{k_0}\alpha S|W_y|^2$ applies in (14).

On $B$ and positive stress the resulting integrand from the regular velocity is
$$
     -R\cdot\partial_y(G'(v)\xi)
       =\frac{3\alpha}{g_*}\left[-v^2 G''(v)S_y^2+
                                    vG'(v)S^2|\xi_y|^2\right].
$$
The transport term retained in Section 4 contributes at most $vG'-G$ times the density in (8). Combining the two via (10) yields
$$
 \mathcal P_{k_0}(t_2)+
 \int_{[t_1,t_2]\cap B}\int_{\{S>0\}}\frac{\alpha}{g_*}
    \left[\tfrac32 k_0^2G(1/S)^3 S_y^2+
                    3k_0G(1/S)^2 S^2|\xi_y|^2\right]dy\,d\tau
       \le \mathcal P_{k_0}(t_1).                                     \tag{19}
$$
This holds for each $k_0>0$ on the same subsequence. As $k_0\downarrow0$, monotone convergence gives (3), with $\mathcal P\le\sqrt{m\int|Z|\,dy}$ by Cauchy–Schwarz. Thus even the slice definition in (3) is nonincreasing at *all* times in this clock.

The extra term in (19) also has a geometric consequence. If any one capped functional stays constant over a time interval, $W$ must be spatially constant for almost every time of that interval in $B$. Absolute continuity and the zero-set bound force that constant to be nonzero. Equation (5) would give a nonzero constant derivative of a periodic position with no singular part, which is impossible. Hence every capped functional decreases strictly on intervals of positive limiting physical duration. This conclusion does not imply strict decrease of the uncapped functional.

## Scope

The Lean statement [`phase_through_zeros`](../../LengthGrowth/LongChords/ZeroConclusion.lean) uses (1) and (2). It gives one subsequence for all caps, the uncapped phase and the moving-time limits. For an already extracted limit, `Limit.through_zeros` takes (9) directly. The [proof index](../PhaseThroughZeros/README.zh.md) follows the argument through the crossing and return estimates, (19), and removal of the cap. Smoothness on the closed time slab includes a local smooth extension at the initial slice. The flow equation is required only on the slab.

The extra small-stress hypothesis enters the return estimate. Whether it follows from (1) alone, and how to sum errors across successive rescalings, are separate questions. The phase inequality gives no unconditional fourth-root bound. [The global examples](../../LengthGrowth/TwoEnds/AllTurnLimits.lean) have a logarithmic factor in the length.
