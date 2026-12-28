# A nonincreasing phase integral in a high-frequency limit

This note treats the regime where a whole long curve consists of rapid elastic waves whose stress stays on one scale. The time interval has fixed positive duration. There is no uniform instantaneous bound on the force, so loss of bending energy may concentrate in time. All arguments here are analytic.

## 1. Statement

Let $K_j\to\infty$. Consider smooth closed free elastic flows on $0\le t\le T_0$, in physical units. Denote the arclength, tangent, left normal, curvature and force by $s,T,N,k,F=k_{ss}+k^3/2$. Put
$$
 \epsilon=K_j^{-2},\quad \sigma=s/K_j,\quad X=X_{\rm phys}/K_j,\quad
 u=k/K_j,\quad p=k_s/K_j^2,\quad e=u^2/2,\quad f=F/K_j,
 \quad W=eT+pN,\quad S=|W|.
$$
Assume that throughout the slab, for fixed positive $c,C$,
$$
 c\le L_j(t)/K_j\le C,\qquad c\le S\le C.                              \tag{1}
$$
After translations, changes of spatial and time coordinates specified below, and passing to a subsequence, there is a limiting curve $X(y,\tau)$, Lipschitz in the spatial circle $y\in\mathbb R/\mathbb Z$. The rescaled total bending $E_j/K_j^3$ converges uniformly in this time coordinate to $m(\tau)>0$. Then
$$
 \mathcal P(\tau)=\int_{\mathbb R/\mathbb Z}\sqrt{m(\tau)|X_y(y,\tau)|}\,dy
 \quad\text{has a nonincreasing representative.}                     \tag{2}
$$
At regular times of this limit, the stress is determined by $W/S^2=X_y/m$ and
$$
 \mathcal P=m\int S^{-1/2}\,dy .
$$
At any sequence of times converging in the new clock with bounded $\int f^2\,d\sigma$, the geometric phase integral $b\int\sqrt S\,d\sigma$ converges to $\mathcal P$ computed from the spatial derivative of the uniform limit there. The constant $b$ is the mean of $u^2/(2S)$ on the unforced periodic orbit. The original phase integral is $K_j^2\int\sqrt S\,d\sigma=\int (k^4/4+k_s^2)^{1/4}\,ds$.

We prove an inequality of distributions for (2), so the value at an isolated exceptional time is not assigned by the monotonicity assertion. The statement does not claim a uniform bound on phase along the original flows. In particular (1) excludes zeros of stress and comparable contributions from arbitrarily different stress scales.

## 2. Exact coordinates and estimates

Write $D=\partial_\sigma$. In the rescaled curve the basic identities are
$$
 DX=T,\quad \epsilon DT=uN,\quad \epsilon Du=p,\quad
 \epsilon Dp=-ue+\epsilon f,\qquad DW=fN.
$$
Put $\mu=e+\epsilon^2$ and $m_j=\int\mu\,d\sigma$. Use the coordinate on the unit circle in which $g=d\sigma/dy=m_j/\mu$. For a tangential velocity $V$ in $X_t=-fN+VT$ the identities are
$$
 \frac{g_t}{g}=\frac{u f}{\epsilon}+DV,\quad
 T_t=(-Df+Vu/\epsilon)N,\quad
 u_t=-\epsilon D^2 f-u^2 f/\epsilon+V p/\epsilon,
$$
$$
 (g\mu)_t=g\left[-f^2+\epsilon uf+
                   D\big(pf-\epsilon u Df+\mu V\big)\right].
$$
Thus, with $d_j=\int f^2\,d\sigma$,
$$
 (m_j)_t=-d_j+\epsilon\int uf\,d\sigma,\qquad
 H_j=pf-\epsilon u Df+\mu V,\qquad
 (H_j)_y=(m_j)_t+g(f^2-\epsilon uf).
$$
Fix the remaining spatial translation by giving $H_j$ zero mean in $y$. This is possible since a time-dependent shift adds a spatial constant to $H_j$. The total rescaled bending $\int e\,d\sigma$ has derivative $-d_j$. In particular $\int_0^{T_0} d_j\,dt\le C_1$ by (1). Eliminating $V$ and integrating the derivative of $f$ once in space gives the exact equation
$$
 m_j X_t= -g\big[(3e+\epsilon^2)N+2pT\big] f
                    +\epsilon\,\partial_y(uTf)+ H_j X_y .             \tag{3}
$$

A useful consequence of the lower stress bound is
$$
 |I|_\sigma\le C_1\left(\int_I e\,d\sigma+\epsilon\right)
$$
on every interval of the lift. Indeed on each interval of $\sigma$-length $\epsilon$, change variables to $z=\sigma/\epsilon$. Then $u_z=p$ and $c^2\le u^4/4+p^2\le C^2$. If $|u|$ stayed less than a sufficiently small constant, $p$ would be bounded away from zero and have constant sign, which is impossible on a unit interval with $u$ that small. Since $|p|\le C$, the integral of $u^2$ has a fixed positive lower bound on each unit interval. Summing over full intervals proves the estimate. In particular, discarding finitely many $j$, we have
$$
 c_1\le m_j\le C_1,\qquad
 \int_I g\,dy\le C_1(|I|_y+\epsilon),\qquad |X_y|=g.                 \tag{4}
$$

To handle time concentration let
$$
 \Delta_j=T_0+\int_0^{T_0}d_j\,dt,\qquad
 \tau=\Delta_j^{-1}\left(t+\int_0^t d_j\,dt\right),\qquad
 \alpha_j=\frac{dt}{d\tau}=\frac{\Delta_j}{1+d_j}.
$$
Use $\tau\in[0,1]$ from now on and write $\widehat H_j=\alpha_j H_j$. Thus $\alpha_j d_j=\Delta_j-\alpha_j$, $m_j$ is uniformly Lipschitz, and $\widehat H_j$ is uniformly bounded in $L^\infty_\tau BV_y$ and in $L^\infty$. Passing to a subsequence,
$$
 \Delta_j\to\Delta,\qquad \alpha_j\rightharpoonup^*\alpha,\qquad
 m_j\to m\ \text{uniformly},\qquad \widehat H_j\rightharpoonup^* H.
$$
All weak-star function limits here use $L^\infty$ on the indicated compact time or space-time domain. Also as measures
$$
 \alpha_j g f^2\,dy\,d\tau\rightharpoonup\nu,\qquad
 d=\Delta-\alpha,\qquad m'=-d,\qquad H_y=\nu-d\,dy\,d\tau.             \tag{5}
$$
Indeed the contribution of $\epsilon\alpha_j\int |uf|\,d\sigma$ tends uniformly to zero. The time marginal of $\nu$ is $d\,d\tau$, so below we also write $\nu_\tau$ for its spatial disintegration.

After a fixed translation of each initial curve giving it zero initial mean, $X_j$ converges uniformly along a subsequence to $X$. To check this, (3) and (4) bound $\partial_\tau X_j$ in $L^\infty_\tau W^{-1,1}_y$ in the sense of a sum of an $L^1$ function and the derivative of an $L^1$ function with uniformly bounded norms. Testing with a constant controls the mean, and (4) controls the oscillation. Smoothing in $y$ at a fixed width $\eta$ gives a uniformly Lipschitz family in time with a uniform approximation error $C_1(\eta+\epsilon)$ by (4). A diagonal argument proves uniform compactness. The limit is Lipschitz in $y$.

## 3. Strong stress recovery wherever physical time advances

The identities
$$
 T=e W/S^2-p\,J W/S^2,\qquad DW=fN
$$
with $J$ rotation by $\pi/2$ imply, on any subinterval of one spatial period,
$$
 \left|X_j(y_2)-X_j(y_1)-m_j\int_{y_1}^{y_2} W_j/S_j^2\,dy\right|
 \le C_1\epsilon(1+\sqrt{d_j}).                                      \tag{6}
$$
Indeed integrate $p=\epsilon Du$ by parts and use (1). Moreover
$$
 |W_j(y_2)-W_j(y_1)|\le C_1 \sqrt{d_j}\sqrt{|y_2-y_1|+\epsilon}.
$$
At any convergent sequence of times with bounded $d_j$, the uniform limit in (6) therefore determines $W$ uniquely by $W/S^2=X_y/m$ at the limit time. In particular $X_y$ has a continuous representative with norm bounded above and below there. The inversion $W\mapsto W/|W|^2$ is its own inverse.

Put $B=\{\tau:\alpha(\tau)>0\}$. For almost every $\tau\in B$, $\limsup_j\alpha_j(\tau)>0$, by testing weak-star convergence on the set where this fails. The preceding argument recovers $W$ at that time and gives
$$
 \int_0^1\alpha_j\sup_y|W_j-W|^2\,d\tau\longrightarrow0.                \tag{7}
$$
Here $W$ is extended by a bounded measurable value on the complement of $B$. Indeed at a fixed such good time every subsequence with $\alpha_j$ bounded below has the same uniform spatial limit, so the weighted integrand tends to zero. On the complement of $B$ use $\int_{B^c}\alpha_j\to0$. A measurable version on $B$ is given by inversion of the uniform limit of spatial difference quotients of $X/m$.

## 4. Phase measure and the translation projection

Take the space-time measures $\alpha_j g\,dy\,d\tau$ marked by $(u,p,T)$ and denote them by $\Lambda_j$. All marks take values in a fixed compact set. Along a subsequence let
$$
 \Lambda_j\rightharpoonup\Lambda,\qquad f_j\Lambda_j\rightharpoonup F_*\Lambda.
$$
Such a density exists with the projection of $F_*^2\Lambda$ onto $(y,\tau)$ bounded above by $\nu$. This follows by Cauchy–Schwarz and the variational representation of a square as $\sup_z(2az-z^2)$, tested against continuous functions of all marks with an arbitrary continuous nonnegative space-time weight. By (4) the projection of $\Lambda$ is bounded above by $C_1\alpha\,dy\,d\tau$: first test in a fixed spatial interval, then use finite unions and approximation. By (7) its marks satisfy $eT+pN=W(y,\tau)$ almost everywhere. To justify testing by measurable $W$, approximate $W$ in $L^1_\tau C_y$ by continuous functions with bounded norm, using $\int g\,dy\le C$ at all times.

For fixed $(y,\tau)$ on $B$, the conditional probability of the marks is the uniform time law $\pi$ of the unforced orbit
$$
 u'=p,\qquad p'=-u^3/2,\qquad T'=uN,\qquad eT+pN=W(y,\tau).
$$
Indeed test $\epsilon D$ of any smooth function of the marks against a smooth space-time weight, integrate by parts, and use that the error $\epsilon f$ vanishes in $L^1(\Lambda_j)$. This proves invariance of the conditional probability, first on a countable dense set of tests. The fixed nonzero stress set is a single periodic orbit with nonvanishing speed, since $u^4/4+p^2=S^2$ and $T$ is determined by $u,p,W$. The invariant probability is unique.

Write $\xi=W/S$, $x=e/S$, $w=p/S$. Thus $T=x\xi-wJ\xi$ and $N=w\xi+xJ\xi$. If $\theta$ is the angle of $T$ measured from $\xi$, then $x=\cos\theta,\ w=-\sin\theta$ and $-\pi/2\le\theta\le\pi/2$. The projected orbit probability is proportional to $d\theta/\sqrt x$, by $\theta'=u$ on both sign branches. Consequently
$$
 \langle x\rangle=b>0,\quad \langle x^2\rangle=1/3,\quad
 \langle x^3\rangle=3b/5,\quad \langle w^2\rangle=2/3,\quad
 \langle xw\rangle=0.
$$
The powers follow by integration by parts of the cosine moments. Brackets mean $\pi$-average. Since $g(e+\epsilon^2)=m_j$, we obtain
$$
 \Lambda=\alpha g_*\,dy\,d\tau\,\pi,\qquad g_*=\frac{m}{bS}.            \tag{8}
$$
The same phase calculation without time integration applies on every convergent sequence of times with bounded $d_j$. This proves the endpoint phase formula stated in Section 1.

The key projection is
$$
 \big\langle(3eN+2pT)F_*\big\rangle
              =3bS\big\langle N F_*\big\rangle.                      \tag{9}
$$
To prove it use the weighted cubic curvature identity. For any smooth function $h$ of the absolute tangent angle, with primes denoting angular derivatives, the exact material identity is
$$
 \epsilon (g u^3 h)_t
 =g\left[-3\epsilon^2 u^2 h D^2 f-2u^4 h f
          -\epsilon u^3 h' Df+\epsilon D(Vu^3h)\right].
$$
Multiply by a smooth space-time test compactly supported away from the time endpoints, convert to $\tau$ and integrate by parts. The left side tends to zero. On the right integrate the first term twice and the third term once. The coefficient multiplying $f$ when both differentiations stay on the fast factors is
$$
 (-6S^2+5u^4/2)h-12u^2p h'-2u^4 h''-6\epsilon u f h .
$$
The last term contributes $O(\epsilon)$ after integration. All terms with a spatial derivative on a test tend to zero since $D\phi=\mu\phi_y/m_j$ is bounded and $D^2\phi=O(1/\epsilon)$. For the transport term after one integration by parts use
$$
 V D\phi=(H_j-p f+\epsilon u D f)\phi_y/m_j .
$$
Integrate $D f$ once more by parts. The remaining prefactor $\epsilon$ and the bounds on $\alpha_j d_j$, $\widehat H_j$ show that this contribution also vanishes. Thus, after dividing by $2S^2$ and disintegrating, we have for almost every point on $B$
$$
 \langle F_*\,\mathcal Lh\rangle=0,\qquad
 \mathcal Lh=(5x^2-3)h-12xw h'-4x^2h'' .
$$
Use a countable dense family in $C^2$ on the circle before choosing the angular origin to be $\xi$ at an individual point.

For any smooth $\psi$ on the semicircle with $\langle x\psi\rangle=\langle w\psi\rangle=0$ there is a smooth solution of $\mathcal Lh=\psi$ up to the endpoints. Indeed put $v=\sqrt{x}\,h$. Then
$$
 \mathcal Lh=-4x^{-1/2}(x^2v')',\qquad
 v'(\theta)=-\frac{1}{4x^2}\int_{-\pi/2}^\theta\sqrt{\cos t}\,\psi(t)\,dt .
$$
The integral vanishes also at the right endpoint by the first orthogonality. Thus $v'$ is the inverse square root of distance to either endpoint times a smooth function. Set $v(-\pi/2)=0$. Integrating $v'$ over the semicircle, using $(\tan\theta)'=1/x^2$ and the second orthogonality, gives $v(\pi/2)=0$ as well. Therefore $h=v/\sqrt x$ is smooth up to both endpoints and has a $C^2$ extension to the angular circle. Apply this to
$$
 \psi_1=5xw-3bw,\qquad \psi_2=5x^2-2-3bx .
$$
Both orthogonalities hold by the stated orbit moments. These are precisely the two components along $\xi,J\xi$ of $(3eN+2pT-3bS N)/S$. This proves (9).

## 5. Effective evolution and dissipation

Passing to the limit in $\partial_y W_j=g f N$ after multiplication by $\alpha_j$ gives $W_y=g_*\langle N F_*\rangle$ on $B$, by (7)–(8). Orthogonal projection onto the two functions $w,x$ now gives
$$
 \nu_\tau\ \ge\ \frac{\alpha}{g_*}
   \left(\frac32 |S_y|^2+3S^2|\xi_y|^2\right)dy
 \quad\text{for almost every }\tau\in B.                            \tag{10}
$$
In particular $\sqrt{\alpha}\,W_y$ and $\sqrt{\alpha}\,X_{yy}$ are square integrable there. In (3) multiplied by $\alpha_j$ the term with the explicit spatial divergence tends to zero in distributions. For $\widehat H_j (X_j)_y$ use the product rule in $y$, uniform convergence of $X_j$ and (5) to get $H X_y$. Using (9) yields on the whole time interval
$$
 X_\tau=qX_y+R,\qquad q=H/m,\qquad
 R=-3\alpha W_y/g_*\ \text{on } B,\quad R=0\ \text{on }B^c.          \tag{11}
$$
Here $R/\sqrt\alpha$ is square integrable on $B$ and $q_y=(\nu_\tau-d\,dy)/m$ as measures in $y$. In particular $X_\tau\in L^2$. The identity $X_y=m\xi/S$ is needed only on $B$.

## 6. Passage to the phase integral, including times of concentrated loss

Write $Z=X_y$. On $B$ this is $m\xi/S$, bounded away from zero. On $B^c$ it is only known to be bounded. Use
$$
 Y_h(y)=\frac{X(y+h/2)-X(y-h/2)}h,\qquad
 \phi_\kappa(Y)=(|Y|^2+\kappa^2)^{1/4}
$$
for $0<h<h_0<1/2$, $\kappa>0$. Denote the centered box average of width $h$ by $\rho_h*$ and the average of the two shifts by $\pm h/2$ by a bar. Thus $Y_h=\rho_h* Z$ and $\partial_h(hY_h)=\bar Z$. For fixed $h,\kappa$ one can differentiate $\mathcal P_{h,\kappa}=\sqrt m\int\phi_\kappa(Y_h)\,dy$ in time by the ordinary Sobolev chain rule and (11). With $\phi=\phi_\kappa$ the result is
$$
 \mathcal P_{h,\kappa}'=\frac{m'}{2\sqrt m}\int\phi(Y_h)
                  +\sqrt m\,(\mathcal T_h+\mathcal R_h),
$$
$$
 \begin{aligned}
 \mathcal T_h&=-\int\phi(Y_h)\,d\overline{q_y}
          +\int (\rho_h*q_y)\,D\phi(Y_h)\cdot\bar Z\,dy,\\
 \mathcal R_h&=-\int(\rho_h*R)\cdot D^2\phi(Y_h)(Y_h)_y\,dy .
 \end{aligned}                                                        \tag{12}
$$
Indeed the centered difference quotient of $qZ$ is $\bar q (Y_h)_y+(\rho_h*q_y)\bar Z$ almost everywhere. Integration by parts against $\bar q$ is valid since $Y_h$ is Lipschitz in $y$. The letters $D\phi,D^2\phi$ here mean the Euclidean gradient and Hessian.

First take the limit $h\downarrow0$ on $B$. At almost every such time $Z$ is continuous and in $H^1$, so $Y_h$ and $\bar Z$ converge uniformly to it. The transport term tends to $\int(D\phi(Z)\cdot Z-\phi(Z))\,dq_y$ by weak convergence of the two translated or averaged measures. It is bounded uniformly in time for fixed $\kappa$ by the total variation bound on $q_y$. For the $R$ term, $\sqrt\alpha\,(Y_h)_y$ converges in $L^2(B\times\mathbb T)$ to $\sqrt\alpha\,Z_y$ and $(\rho_h*R)/\sqrt\alpha$ converges in that same space to $R/\sqrt\alpha$. This justifies passage in $L^1$ to $-\int R\cdot\partial_y D\phi(Z)\,dy$. We can next let $\kappa\downarrow0$ on $B$ because $|Z|$ is bounded away from zero there. For $\phi(Z)=\sqrt{|Z|}$,
$$
 D\phi(Z)=\frac{\sqrt S\,\xi}{2\sqrt m},\qquad D\phi(Z)\cdot Z=\phi(Z)/2 .
$$
Combining all three terms in (12) with $m'=-d$ gives
$$
 -\frac12\int\frac{d\nu_\tau}{\sqrt S}
 +\frac12\int\frac{\alpha}{g_*\sqrt S}
     \left(\frac32 |S_y|^2+3 S^2|\xi_y|^2\right)dy\ \le\ 0             \tag{13}
$$
by (10).

On $B^c$ the term $\mathcal R_h$ vanishes. Here we average (12) over $h\in[\eta,h_0]$ with probability measure $dh/(h\log(h_0/\eta))$, then take $\eta\downarrow0$ before $\kappa\downarrow0$. Denote this average by square brackets. It leaves all the preceding limits on $B$ unchanged. The part of $\mathcal T_h$ from the constant measure $-d\,dy/m$ is exactly
$$
 \frac{d}{m}\int\big(\phi(Y_h)-D\phi(Y_h)\cdot\bar Z\big)dy .
$$
Since box averages and translations of $Z$ converge in $L^1$, after adding the term from $m'$ this part tends to zero in the successive limits. Indeed $\phi_\kappa(Z)/2-D\phi_\kappa(Z)\cdot Z$ is bounded by $\sqrt\kappa/2$.

For the remaining positive measure $\gamma=\nu_\tau/m$ define
$$
 A_h=\int\phi(Y_h)\,d\bar\gamma,\qquad
 B_h=\int(\rho_h*\gamma)\,\phi(Y_h)\,dy .
$$
The contribution in (12) is
$$
 -2A_h+B_h+\int(\rho_h*\gamma)D\phi(Y_h)\cdot Y_h\,dy
                  +h\partial_h B_h
 \ \le\ -2A_h+\tfrac32 B_h+h\partial_h B_h .                          \tag{14}
$$
This follows from $\bar Z=Y_h+h\partial_h Y_h$ and $\partial_h(h\rho_h*\gamma)=\bar\gamma$. These equalities can be used under the integrals for almost every $h$ by writing the box average explicitly and applying Fubini, since $X$ is spatially Lipschitz. In particular $B_h$ is locally absolutely continuous in $h>0$ and uniformly bounded, so the last term has logarithmic average tending to zero.

For the homogeneous function $\phi_0(Y)=\sqrt{|Y|}$ the triangle inequality for an interval crossing a point $w$ gives
$$
 \phi_0\big(Y_h(w+(v-1/2)h)\big)
 \le \sqrt v\,\phi_0\big(Y_{vh}(w+vh/2)\big)
      +\sqrt{1-v}\,\phi_0\big(Y_{(1-v)h}(w-(1-v)h/2)\big)
$$
for $0<v<1$. Integrate first in $v\in[0,1]$ and then in $w$ against $\gamma$. Under logarithmic averaging, replacing $h$ by $vh$ in a bounded integrand changes its average by at most $2\|\cdot\|_\infty |\log v|/\log(h_0/\eta)$, and likewise for $1-v$. Since $\int_0^1\sqrt v\,dv=2/3$, we get
$$
 [B_h]\le \tfrac43[A_h]+C_2\sqrt\kappa+
                        C_2/\log(h_0/\eta).                           \tag{15}
$$
Here we used $0\le\phi_\kappa-\phi_0\le\sqrt\kappa$ and the uniform bound on the mass of $\gamma$. The factor $4/3$ in (15) cancels the factor $3/2$ against $2$ in (14). Thus the averaged contribution of $\gamma$ has nonpositive upper limit after both limits.

Finally test the time derivative of the averaged $\mathcal P_{h,\kappa}$ against any nonnegative smooth compactly supported function of $\tau$. Its distributional limit is the derivative of (2), by $L^1$ convergence of spatial averages and boundedness. The upper bound on this derivative is nonpositive by (13)–(15). This proves (2).

## Scope

The [Lean theorem](../../LengthGrowth/LongChords/MacroscopicPhase.lean) selects a single subsequence and identifies the phase on moving slices of bounded dissipation. [The proof guide](../MacroscopicPhase/README.zh.md) specifies the representatives and the smooth extension at the initial slice. The extension need not solve the equation at negative times.

The clock accommodates bending loss concentrated in physical time. The stress bounds in (1) remain essential here. [The zero-stress theorem](PhaseThroughZeros.md) replaces the lower stress bound by an additional weighted loss condition. Neither result bounds the phase over successive changes of scale. The [global examples](../../LengthGrowth/TwoEnds/AllTurnLimits.lean) rule out an unrestricted fourth-root upper bound.
