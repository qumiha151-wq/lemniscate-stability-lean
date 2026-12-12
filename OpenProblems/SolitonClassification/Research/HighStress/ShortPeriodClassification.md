# Short support periods and the number of inflections at high stress

Consider periodic similarity supports in the normalization $a^2+b^2=1$, $a>0$. A *support period* $\ell$ repeats the curvature $k$, its derivative, and the two components of $X$ in the moving tangent frame. Its tangent rotation $\alpha=\int_0^\ell k\,ds$ need not be a multiple of $2\pi$. A *closed period* additionally repeats the reconstructed point and frame. A support period is closed exactly when $\alpha\in 2\pi\mathbb Z$.

Use the notation of [the high-stress limit](SmallPitchLimits.md) and [the phase equations](ExponentialPitch.md). In particular
$$
 S=(k^2/2)T+k'N,\qquad A^2=\max |S|,\qquad \tau=s/A,\qquad
 \varepsilon=A^{-2},\qquad w=|S|/A^2 .
$$
Let $m$ count distinct curvature zeros in a half-open interval of length $\ell$. We may also take $m$ to count only sign-changing zeros, as all the zeros used in the lower estimates will be simple. The support equations are analytic and $k$ is not identically zero on a periodic support, so the count is finite. Let $P$ be the period of $U''=-U^3/2$, $U(0)=\sqrt2$, $U'(0)=0$. Set
$$
 \gamma=\frac1P\int_0^P\frac{U^2}{2}\,d\phi,\qquad
 \omega=\sqrt{\gamma/3},\qquad \kappa_*=\frac{\pi}{P\omega}
                                      =\sqrt{\frac{3\pi}{8}}.
$$

The speed $\gamma$ agrees with the one in [the high-stress limit](SmallPitchLimits.md). Integrating the derivative of $U^{4j+1}U'$ over one period gives the same recurrence for the even moments of $u=U^2/2$. Uniform polynomial approximation of the square root then identifies the two means of $u$.

**Short periods.** There are two smooth signed families of supports, described below, each with $b=0$ and precisely two simple inflections per least support period. For all sequences of periodic supports with $A\to\infty$ outside these families, and **any** choice of support periods,
$$
 \liminf\frac{\ell}{A}\ge\frac2\omega,\qquad
 \liminf\frac m{A^2}\ge\kappa_* .                                      \tag{1}
$$
In particular every sequence of mixed rotating and dilating supports with $A\to\infty$ obeys both bounds. Over **closed periods**, (1) holds for all families without exception. If $\min w\ge\delta>0$ along the sequence, the second bound in (1) improves to $(1+\delta)\kappa_*$ for supports outside the two families, and to $2(1+\delta)\kappa_*$ over closed periods without exception.

**Turning and embedding.** If $\min w\ge\delta>0$, at sufficiently large $A$ one has $|\alpha|\ge c_\delta\ell/A$ over every support period. In particular any sequence of zero-turn closed immersions with $A\to\infty$ has $\min w\to0$. For closed periods with turning number $\pm1$ and $\min w\ge\delta>0$, the immersion is embedded once $A$ is sufficiently large depending on $\delta$.

These are asymptotic results. They do not determine the periodic dynamics for all long support periods or rule out high-stress mixed solutions of very small pitch.

## The phase return

For this construction use a free large scale $r$ in place of $A$, so temporarily $\tau=s/r$, $\varepsilon=r^{-2}$, $Y=X/r$, $w=|S|/r^2$, $e=S/|S|$, $\chi=Y\cdot e$ and $\zeta=Y\cdot Je$. Here $J$ is the positive quarter turn. Write $K=k/r=\sqrt w U(\phi)$, $V=k'/r^2=w v(\phi)$, where $u=U^2/2$, $v=U'$. With $p=a\chi-b\zeta$, $q=b\chi+a\zeta$, $L=pv+qu$, the phase equations give
$$
 z=(\chi,\zeta,w),\qquad
 \frac{dz}{d\phi}=\varepsilon
 \frac{(u-\zeta uL/w,\ -v+\chi uL/w,\ -vL)}
      {\sqrt w+\varepsilon U L/(2w)} .                               \tag{2}
$$
Conversely (2) reconstructs the support whenever $w>0$ and the denominator is positive. Indeed use $d\tau/d\phi=\varepsilon/(\sqrt w+\varepsilon UL/(2w))$ and $\dot e=-(uL/w)Je$, where a dot denotes $d/d\tau$. Then $Y=\chi e+\zeta Je$ has derivative $T=ue-vJe$. The angle of $T$ relative to $e$ has phase derivative $U$, since $u'=Uv$, $v'=-Uu$. Its total angle therefore has slow derivative $\sqrt w U/\varepsilon$, as required. Differentiation of $K,V$ yields $\varepsilon\dot K=V$ and $\varepsilon\dot V=-K^3/2-\varepsilon L$.

Use the section $\phi=0\bmod P$. Its return after a phase increment $P$ is
$$
 \mathcal P_{\varepsilon,b}(z)=z+\varepsilon P(G_b(z)+O(\varepsilon)),\qquad
 G_b(z)=\frac{1}{\sqrt w}
 \left(\gamma-\frac{\zeta q}{3w},\frac{\chi q}{3w},-\frac{2p}{3}\right).
                                                                         \tag{3}
$$
Here and below we use $a=\sqrt{1-b^2}$ near $b=0$. The remainder inside parentheses is $O(\varepsilon)$ also in first derivatives in $z,b$ on compact sets with $w>0$. In fact the right side of (2) is smooth for small signed $\varepsilon$ and solutions move by $O(\varepsilon)$ over the fixed phase interval. The integral equation on that interval has a smooth solution depending on $z,b,\varepsilon$ by the implicit function theorem on continuous paths, since the derivative of the equation written as path minus initial value minus integral is the identity at $\varepsilon=0$. Dividing the displacement by $\varepsilon P$ leaves a smooth integral, whose value at zero follows from $\overline v=\overline{uv}=0$, $\overline{u^2}=1/3$ and $\overline{v^2}=2/3$.

Set $w=1$ on the section by choosing $r=\sqrt{|S|}$ there. The zeros of $G_b(\chi,\zeta,1)$ are
$$
                  \chi=b=0,\qquad \zeta=\zeta_0=\pm\sqrt{3\gamma}.
$$
Indeed $q$ cannot vanish there, which gives $\chi=0$, then $p=0$ gives $b=0$. At each zero the Jacobian in $(\chi,\zeta,b)$ is
$$
 \begin{pmatrix}0&-2\zeta_0/3&0\\
                 \zeta_0/3&0&0\\
                 -2/3&0&2\zeta_0/3\end{pmatrix}.
$$
It is invertible. Thus near each zero the normalized fixed point equation has a unique smooth family for small $\varepsilon$. Equation (2) is reversible under
$$
 (\chi,\zeta,w,\phi,b)\longmapsto(-\chi,\zeta,w,-\phi,-b).
$$
This takes a periodic orbit to a periodic orbit with the same section value of $w$ and the same sign of $\zeta$. Uniqueness on each branch forces $\chi=b=0$ at the section exactly.

Since $\phi$ increases and a repeated support state repeats the circular phase, the first section return gives the least support period. The two zeros of $U$ in one phase turn are simple. The tangent angle relative to $e$ returns to its initial value as a real number since $u\ge0$. Integrating the rotation of $e$ and the time change over one phase turn gives
$$
       \alpha=-\varepsilon P\zeta_0/3+O(\varepsilon^2),\qquad
       \ell=(P/r)(1+O(\varepsilon)),\qquad A/r=1+O(\varepsilon).
$$
The angle has nonzero derivative at zero, with opposite signs on the two families. Hence each sufficiently small nonzero signed rational $\alpha/(2\pi)=h/j$ in lowest terms with $j>0$ gives a unique parameter on the family with matching angle sign, locally at this high-stress end. The first closed period consists of $j$ support periods, with turning number $h$ and $2j$ simple inflections. The two signs here keep track of oriented section data. No claim of distinct unoriented images is needed.

## Short orbits must be fixed points

Return to the scale $A$ and write $t=\ell/A$. For a sequence with $A\to\infty$, we have $|Y|\le C$ and $b\to0$ by [the high-stress estimates](SmallPitchLimits.md). Put the origin at a maximum of the stress. Since $|\dot w|\le C$, if $t\to0$ then $w\ge1/2$ throughout for large indices. The phase is increasing with speed between $c/\varepsilon$ and $C/\varepsilon$. It advances $jP$ in the support period for an integer $j\ge1$ satisfying $j\varepsilon\to0$.

Take the cyclic list $z_i$ of the $j$ successive section points and write $\Delta_i=z_{i+1}-z_i$. On a compact convex set containing the list with $w\ge1/2$, (3) shows that $\mathcal P_{\varepsilon,b}-I$ has Lipschitz constant at most $C\varepsilon$. Consequently, with $M=\max_i|\Delta_i|$,
$$
 |\Delta_i-\Delta_k|\le C\varepsilon j M,\qquad
 \sum_i\Delta_i=0,\qquad M\le C\varepsilon j M .
$$
Thus all increments vanish. This fixed point belongs to one of the two families for large indices. Indeed at the section $r=A\sqrt w\to\infty$, the position in scale $r$ is bounded and (3) forces every limit at the renormalized section $w=1$ to be one of the two zeros. The same fixed point conclusion applies whenever $w$ stays bounded below and all increments vanish, even if $t$ does not tend to zero.

It follows that outside the families $\liminf t>0$. Also $\varepsilon m\to0$ would imply $t\to0$, because any fixed positive lower bound for $t$ allows a fixed slow-time subinterval near maximum stress with $w\ge1/2$. Such a subinterval already contains at least $c/\varepsilon$ simple zeros.

## Quantitative lower bounds

First consider supports outside the short families. Pass to a subsequence with $t\to t_0\in(0,\infty]$ and the locally uniform limit of $Y,W$ from [SmallPitchLimits.md](SmallPitchLimits.md), where $W=S/A^2$. Write $w_0$ for the limiting stress magnitude. In the component of $w_0>0$ containing the origin the limiting oscillator in time $\sigma$, with $d\tau/d\sigma=\sqrt{w_0}$ and $\sigma(0)=0$, gives
$$
 w_0=\cos^2(\omega\sigma)+\rho\sin^2(\omega\sigma),\qquad 0\le\rho\le1.
                                                                         \tag{4}
$$
Indeed $\Pi=W/\sqrt{w_0}$ in the limit is a vector harmonic oscillator of frequency $\omega$ and squared norm $w_0$. The value $w_0(0)=1$ is a maximum, so $\Pi(0)$ and $\Pi_\sigma(0)$ are perpendicular, and $\rho=|\Pi_\sigma(0)|^2/\omega^2\le1$. The component extends throughout $\mathbb R$ when $\rho>0$, and over $|\sigma|<\pi/(2\omega)$ when $\rho=0$.

Consider the window $|\sigma|<\pi/(2\omega)$ of slow-time width
$$
       T_\rho=\int_{-\pi/(2\omega)}^{\pi/(2\omega)}\sqrt{w_0}\,d\sigma
             \ \ge\ 2/\omega .
$$
We claim $t_0\ge T_\rho$. For finite $t_0$ the limiting $w_0$ is $t_0$-periodic by uniform convergence on compact sets and periodicity before passage to the limit. For $0<\rho<1$, consecutive maxima are separated by exactly $T_\rho$. For $\rho=0$ the component has width $T_0$ with zero endpoints and no interior zeros, so cannot admit a shorter positive period. The infinite $t_0$ case is automatic.

It remains to check the circular limit $\rho=1$ with finite $t_0$. Here $w\to1$ uniformly throughout the support period. The oscillator gives $\chi\to0$, $\zeta\to\zeta_0$ with $\zeta_0=\pm\sqrt{3\gamma}$. Again let $j$ be the number of section returns, so $j\varepsilon P\to t_0$ by the phase equation. The increments above cannot all vanish for large indices. Divide them by $M>0$ and cyclically start where the norm is maximal, obtaining $d_i=\Delta_i/M$. By the mean value formula in (3),
$$
 d_{i+1}-d_i=\varepsilon P(B+o(1))d_i,\qquad
 B=D_z G_0(0,\zeta_0,1)
  =\begin{pmatrix}0&-2\zeta_0/3&\gamma\\
          \zeta_0/3&0&0\\-2/3&0&0\end{pmatrix},
$$
with the error uniform in $i$. Linear interpolation with time step $\varepsilon P$ and cyclic extension gives uniformly Lipschitz functions of norm at most one and norm one at zero. A locally uniform subsequential limit is $t_0$-periodic, of mean zero since the increments sum to zero, and solves $d'=Bd$ by integration of the displayed recurrence. The eigenvalues are $0,\pm 2i\omega$. A nonzero zero-mean periodic solution requires $t_0$ to be a positive multiple of $\pi/\omega=T_1$, proving the claim.

On any fixed compact interval $I$ strictly inside the indicated window, $w$ is bounded below. The phase advances with
$$
 \varepsilon\Delta\phi\longrightarrow\int_I\sqrt{w_0}\,d\tau .
$$
There are two simple zeros per period of $U$, with bounded counting error at the ends. Since $|I|<t_0$ its count gives a lower bound within one support period. Exhausting the window gives
$$
 \liminf\varepsilon m\ \ge\
 \frac2P\int_{-\pi/(2\omega)}^{\pi/(2\omega)}w_0\,d\sigma
       =(1+\rho)\frac{\pi}{P\omega}.
$$
If $\min w\ge\delta$, then $\rho\ge\delta$. For the numerical value write $I_j=\int_0^1 x^j(1-x^4)^{-1/2}\,dx$. The oscillator quadrature gives $P=4\sqrt2 I_0$ and $\gamma=I_2/I_0$. Also $I_j=\tfrac14 B((j+1)/4,1/2)$ by substitution. Thus $I_0 I_2=\pi/4$ by the beta-gamma identity, cancellation and $\Gamma(5/4)=\Gamma(1/4)/4$. For completeness the identity follows by changing the two variables in the product of the gamma integrals to their sum and their ratio to the sum, and $\Gamma(1/2)^2=\pi$ by the Gaussian integral in polar coordinates. This gives $\pi/(P\omega)=\sqrt{3\pi/8}$.

For closed periods with $\rho>0$ the limiting position $Y$ itself returns after $t_0$ if finite. The nondegenerate harmonic ellipse requires a whole revolution, so $t_0$ is a positive integer multiple of $2T_\rho$. Counting over a full window of twice the width gives $2(1+\rho)\kappa_*$ in place of $(1+\rho)\kappa_*$. This argument includes the circular limit of closed periods independently of the increment argument. On the two short families we have $w\to1$ uniformly, and the angle expansion shows that a closed period must repeat the basic support at least $2\pi/|\alpha|$ times. Thus the closed periods there obey $\liminf t\ge2\pi/\omega$ and $\liminf \varepsilon m\ge4\kappa_*$. This proves (1) and its refinements in every case.

## Rotation over long periods and embeddedness

Suppose $\min w\ge\delta>0$. For all sufficiently large $A$ one has $|\zeta|\ge c_\delta>0$ throughout. Otherwise mark a sequence of violating points with $\zeta\to0$ and take the same locally uniform limit, now centered at the marks. The global lower stress bound still holds. But $Y$ and $W$ are parallel at the origin of the limit, so $\Pi$ and $\Pi_\sigma=-Y/3$ are dependent there. The resulting straight oscillator reaches zero stress in finite time, a contradiction. In particular $\zeta$ has constant sign.

The relative angle from $e$ to $T$ is periodic as a real function. Hence
$$
 \frac{\alpha}{t}
 =-\frac1t\int_0^t\frac{p uv+q u^2}{w}\,d\tau
 =-\frac1t\int_0^t\frac{\zeta}{3w}\,d\tau + O_\delta(\varepsilon+|b|).
$$
Indeed use the primitives (4) in [SmallPitchLimits.md](SmallPitchLimits.md) for $uv$ and $u^2-1/3$. The coefficients $p/w,q/w$ have bounded slow derivatives, the endpoint terms cancel by support periodicity, and $q-\zeta=O(|b|)$. This error is uniform even for arbitrarily long periods. The claimed lower bound for $|\alpha|/t$ follows.

For closed periods with fixed nonzero turning number $n$, $t$ is consequently bounded, and bounded away from zero by (1). Take a subsequential limit as before. Since $e=W/w$ converges uniformly on compact intervals to the direction of the limiting oscillator $\Pi$, its net rotation over a closed period converges to that of the limiting direction over $t_0$. This follows by parametrizing the periods on the same unit interval and lifting the uniformly small relative angles. Since the rotation is exactly $2\pi n$, the limiting ellipse is traversed $|n|$ times. In particular along this subsequence
$$
                 t\to 2|n| T_\rho,\qquad
                 m/A^2\to2|n|(1+\rho)\kappa_* .
$$
For $|n|=1$ the limit is a simple ellipse. If a sequence of such immersions had self-intersections, take two distinct coincident parameters and let $h>0$ be their shorter separation in slow time. Then $h\to0$ by injectivity of the limiting ellipse modulo its period. Denote the initial direction of the stress on the shorter arc by $e_*$. The bound on $|\dot e|$ and $T=ue-vJe$ give
$$
                 \int_{\rm arc} T\cdot e_*\,d\tau
                    =\int_{\rm arc} u\,d\tau+O_\delta(h^2).
$$
If $h/\varepsilon\to\infty$, the right side is positive since $u\ge u^2$ and (4) in [SmallPitchLimits.md](SmallPitchLimits.md) gives $\int_{\rm arc}u^2\,d\tau=h/3+O_\delta(\varepsilon+\varepsilon h)$. If $h/\varepsilon$ tends to a finite positive number, pass to a subsequence with initial phase converging modulo $P$ and initial stress magnitude tending to $w_*>0$. In time measured in units $\varepsilon$ from the initial point, $\phi$ then tends to an affine function of slope $\sqrt{w_*}$. The mean of $u$ on the arc has a strictly positive limit because $U$ has only isolated zeros. Finally, if $h/\varepsilon\to0$, the tangent rotates by at most $\sqrt2 h/\varepsilon$ in absolute total variation since $|K|\le\sqrt2$. Its integral cannot vanish. These cases exhaust the subsequential possibilities, proving embeddedness.

The implication for zero turning is solely that the minimum normalized stress tends to zero. If the scaled periods are unbounded, this alone does not locate the small-stress points within bounded scaled distance of a chosen stress maximum.
