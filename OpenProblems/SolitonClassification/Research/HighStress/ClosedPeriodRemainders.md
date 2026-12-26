# Finite-stress remainders in the sharp closed-period bounds

**Lean verification.** The normalized estimates (1) are [`closed_period_remainders`](../../SolitonClassification/Remainders/ClosedPeriodBounds.lean). The three corollaries in the original units are [`physical_period_remainders`](../../SolitonClassification/Remainders/PhysicalPeriodBounds.lean). The formal proof uses a first-order correction for the rotating linear model, then pairs the two orientations before taking norms. For placement it combines the existing sharp length bound with a strict margin between the maximum travel time and the endpoint displacement. The proofs apply to any marked maximum of a closed profile. [Proof index](../Remainders/README.zh.md).

Use the notation of [UniformRadius.md](UniformRadius.md) and [DiameterChains.md](DiameterChains.md). In particular the normalized similarity generator is $d=a+ib$, $a>0$, $|d|=1$, and
$$
 S=(k^2/2)T+k_sN,\quad A^2=\max|S|,\quad
 \epsilon=A^{-2},\quad \delta=\epsilon^{1/3},\quad
 Y=X/A,\quad W=S/A^2,\quad r=\sqrt{|W|},\quad \Pi=W/r,\qquad
 D=\sqrt{3\gamma},\quad \omega=\sqrt{\gamma/3}.
$$
For a closed period of length $L$, write $E$ for its bending energy $\tfrac12\int k^2\,ds$ and $N_0$ for the number of its sign-changing curvature zeros. Choose **any** point of maximum stress, rotate the plane so that $\Pi=1$ there, and write
$$
                 Y/D=u+iv,\qquad t=|v|,\qquad
                 f_t(x)=(\cos^2 x+t^2\sin^2 x)^{1/2}.
$$
The letters $u,v$ in this note denote these initial scalars. They are not fast oscillator variables.

**Theorem.** For every sufficiently large $A$ one has
$$
 \begin{aligned}
 \frac LA&\ge 2D+\frac1\omega\int_{-\pi/2}^{\pi/2} f_t(x)\,dx-C\delta^2,\\
 \frac E{A^3}&\ge D\int_{-\pi/2}^{\pi/2} f_t(x)^3\,dx-C\delta^2,\\
 \frac{N_0}{A^2}&\ge \frac{\pi}{P\omega}(1+t^2)-C\delta^2 .              \tag{1}
 \end{aligned}
$$
The constant is independent of the winding, period and minimum stress. In particular
$$
 \begin{aligned}
 L&\ge 2D(1+1/\gamma)A+c_0 A t^2\log(2/t)-C A^{-1/3},\\
 E&\ge D(4/3+t^2) A^3-C A^{5/3},\\
 N_0&\ge \sqrt{3\pi/8}\,(1+t^2)A^2-C A^{2/3},
 \end{aligned}
$$
where the logarithmic term is defined to be zero at $t=0$. Indeed $t\le1+C\delta^2$ by the radius bound. For the first estimate, integrate $f_t-\cos x=t^2\sin^2x/(f_t+\cos x)$ over $x\in[\pi/4,\pi/2]$, where the denominator is at most $2(\pi/2-x)+t$. For the second use $f_t^3\ge\cos^3 x+(3/2)t^2\cos x\sin^2x$ on the indicated interval.

## 1. A full central portion of a wave

Use $d\tau/d\sigma=r$, $\tau=s/A$, and $x=\omega\sigma$ with zero at the chosen maximum. On bounded intervals with $r\ge r_0\ge K\delta$, $K$ sufficiently large and fixed, compare with the **rotating** mean field
$$
   (Y^d)_\sigma=\gamma\Pi^d,\qquad (\Pi^d)_\sigma=-d Y^d/3 .
$$
Its solution with the same initial data is, with $p=\sqrt d$ near one,
$$
 \Pi^d(x)=\cos(px)-p(u+iv)\sin(px),\qquad
 Y^d(x)/D=(u+iv)\cos(px)+\sin(px)/p .
$$
By (3)–(4) of [UniformRadius.md](UniformRadius.md), retaining the actual generator in the linear comparison and thus omitting the $|b|$ perturbation, one has
$$
            |Y-Y^d|+|\Pi-\Pi^d|\le C\epsilon/r_0^2                     \tag{2}
$$
throughout the interval from zero to the given point, in either direction. Here and below constants are uniform for $|x|\le\pi/2$. We also have $|b|\le C\delta$.

The $\sigma$ derivative of $\Pi$ is bounded, so on a fixed small two-sided interval one can use $r_0=1/2$. By (2) and $r\le1$ we have $|\Pi^d(x)|^2\le1+C\epsilon$ there. Its value is one at zero and its second derivative is bounded. Applying Taylor's formula at $\pm\sqrt\epsilon$ therefore gives
$$
                 |a u-bv|\le C\sqrt\epsilon,\qquad |u|\le C\delta .
$$
In particular $||\Pi^d|-f_t|\le C\delta$ on the whole comparison interval.

Fix a sufficiently large constant $B$ and use the symmetric interval $[-q,q]$, where
$$
      q=\pi/2\quad\text{if }t\ge B\delta,\qquad
      q=\pi/2-B\delta\quad\text{if }t<B\delta .
$$
Write $g(x)=\min(1,f_t(x))$. It is nonincreasing as $|x|$ increases and $g\ge c B\delta$ on this interval for sufficiently large $A$. We claim $r\ge g/2$ throughout. Before the first possible equality we can apply (2) with $r_0=g(x)/2$ to get
$$
                 r(x)\ge f_t(x)-C\delta-C\epsilon/g(x)^2>g(x)/2
$$
for $B$ large enough. This prevents a first failure and ensures that the time change continues. Consequently
$$
              |\Pi-\Pi^d|+|Y-Y^d|\le C\epsilon/g(x)^2,\qquad
              \int_{-q}^{q}g^{-2}\,dx\le C/\delta .                    \tag{3}
$$
The last bound follows from $g\ge c\max(\cos x,\delta)$ on the interval.

## 2. Projection and integration

The endpoint displacement of this arc is at least $2D-C\delta^2$ in the $Y$ plane. To check this, first improve the endpoint error for the position in (3). By (2) in [UniformRadius.md](UniformRadius.md), the difference $Y_\sigma-\gamma\Pi$ is $\Pi$ times a smooth zero-mean periodic function of phase. With $F$ its bounded primitive, differentiating $\epsilon\Pi F/r^2$ leaves this difference up to $O(\epsilon/r^2)$, since $|\Pi_\sigma|,|r_\sigma|\le C$ and the phase speed differs from $r^2/\epsilon$ by $O(1/r)$. The endpoint corrections are $O(\epsilon/r)\le C\delta^2$. Integrate and use (3) to conclude $|Y-Y^d|\le C\delta^2$ throughout. Projecting the endpoint difference of $Y^d/D$ onto the initial real direction now gives
$$
           2\operatorname{Re}\frac{\sin(pq)}p=2\sin q+O(b^2)
                                              =2+O(\delta^2).
$$
The first-order term is purely imaginary.

For each exponent $j=1,2,3$ we also have
$$
                 \int_{-q}^q r^j\,dx
                         \ge\int_{-\pi/2}^{\pi/2} f_t^j\,dx-C\delta^2 . \tag{4}
$$
Replacing $r$ by $|\Pi^d|$ in the integral costs $O(\delta^2)$ by (3). Pair $x,-x$, conjugating the second vector. Their average is
$$
 \frac{\Pi^d(x)+\overline{\Pi^d(-x)}}2
   =\operatorname{Re}\cos(px)-i\operatorname{Im}\big(p(u+iv)\sin(px)\big)
   =\cos x-iv\sin x+O(\delta^2),
$$
since $|u|=O(\delta)$ and $p=1+ib/2+O(b^2)$. By convexity of the $j$th power of the norm this proves (4) on the truncated interval. Any omitted tails have length $O(\delta)$ and $f_t=O(\delta)$ there by the rule for $q$.

## 3. Placement inside a closed period

For sufficiently large $A$ the physical arc just constructed fits in one closed period. Otherwise the arc would contain a pair of parameters one closed period apart, hence with equal $Y$. The scaled length of a closed period is bounded below by a positive constant by [ShortPeriodClassification.md](ShortPeriodClassification.md). Since $d\tau/dx=r/\omega\le1/\omega$, the two $x$ values are separated by at least a fixed positive amount. This is impossible because $\operatorname{Re}Y(x)/D=\sin x+O(\delta)$ uniformly and sine is strictly increasing on $[-\pi/2,\pi/2]$.

The scaled length of this arc is $\omega^{-1}\int r\,dx$ and the remaining length is at least the endpoint displacement. This proves the first line of (1). Its normalized bending equals $\gamma\omega^{-1}\int r^3\,dx+O(\delta^2)$ by (2) of [DiameterChains.md](DiameterChains.md) and the uniform length bound on this particular arc. For the inflection count use the fast phase directly. It increases since $r\ge c B\delta$ on the arc. Its increment satisfies
$$
     \epsilon\Delta\phi=\frac1\omega\int_{-q}^q r^2\,dx
                      +O\left(\epsilon\int_{-q}^q r^{-1}\,dx\right)
                      =\frac1\omega\int_{-q}^q r^2\,dx+O(\delta^2).
$$
There are two simple zeros per fast period up to a bounded counting error at the ends. Now apply (4), $\gamma/\omega=D$ and $\int_{-\pi/2}^{\pi/2} f_t^2\,dx=\pi(1+t^2)/2$ to get the last two lines of (1).
