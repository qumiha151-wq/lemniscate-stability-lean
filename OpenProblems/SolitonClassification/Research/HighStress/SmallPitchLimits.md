# Radius, small pitch and the high-stress limit

> The bounds in (1), including the stronger bound at positive relative stress, now have a [direct proof in Lean](../Decay/README.md). The geometric description of limit trajectories further below is separate.

Use the notation of [the universal pitch bound](UniversalPitch.md). Normalize $a^2+b^2=1$, $a>0$, $D=aI+bJ$. Let
$$
         A^2=\max |S|,\qquad R=\max |X|,\qquad
         S=(k^2/2)T+k'N .
$$
For noncircular periodic supports the following estimates have absolute constants,
$$
                   cA\le R\le CA,\qquad |b|\le C A^{-2/3}.             \tag{1}
$$
If in addition $\min|S|\ge\delta A^2>0$ then $|b|\le C_\delta A^{-2}$. In the normalization of dilation one the same conclusions hold with $b$ replaced by the pitch. This follows because the universal pitch bound gives a fixed positive lower bound for $a$ in unit-generator normalization. In particular nonzero pitch $\beta$ implies a circumradius about the similarity center of at most $C|\beta|^{-3/2}$ at dilation one.

For a sequence with $A\to\infty$, take a maximum-stress point as arclength origin and consider
$$
       Y(\tau)=X(A\tau)/A,\qquad W(\tau)=S(A\tau)/A^2 .
$$
After passage to a subsequence there is a locally uniform limit on the entire line. Each component of $\{W\ne0\}$ in the limit describes a centered ellipse traversed with constant speed $\gamma$, or a straight diameter traversed between its endpoints with that speed. The universal speed $\gamma\in[1/3,1]$ is determined by the oscillator moments below. If a genuine ellipse occurs, it occupies the entire time axis. Inside any open interval of zero stress where $Y\ne0$, the limiting motion is radial with speed one. These assertions describe limits of scaled positions. They do not assert convergence of the original tangents, or classify how all the degenerate segments can join.

## A local scale selection

For clarity we record a local consequence of the two frozen-position arguments in the pitch proof. Along any sequence of reconstructed profiles in the unit-generator normalization, take points $s_i$ with $r_i=|X(s_i)|\to\infty$. Suppose $|F(s_i)|\ge c_0 r_i$ for some $c_0>0$. Then, for each fixed $\ell>0$,
$$
 \liminf_i\,\frac{\max_{|s-s_i|\le\ell r_i}\sqrt{|S(s)|}}{r_i}>0.         \tag{2}
$$
The maximum in this assertion is local. No assumption on the rest of the orbit is needed.

Indeed suppose the ratios tend to zero, suppress the index and write $r=r_i$, $H$ for the local maximum and $h(s)=\sqrt{|S(s)|}$. There is first a point $s_1$ with $|s_1-s_i|\le r^{-1/3}$ and $h(s_1)\ge c_1 r^{1/3}$. Otherwise throughout that interval we have $|k|\le\sqrt2 c_1r^{1/3}$, $|k'|\le c_1^2r^{2/3}$, and $|F'|\le |k||X|+1$ by (1) in the pitch proof. For sufficiently small $c_1$ the force on the right half keeps its sign and magnitude at least $c_0 r/2$. Thus $k''=F-k^3/2$ there keeps its sign and magnitude at least $c_0r/4$, contradicting the bound on $k'$ by integration.

Choose $m\to\infty$ slowly enough that $mH^2/r=o(r)$. Starting at $s_1$, if necessary move from a point $s$ to one within $mh(s)^2/r$ where $h$ more than doubles. The accumulated distance, including the final interval to be checked, is at most $(4/3)mH^2/r$ by geometric summation. Consequently all intervals stay inside the prescribed neighborhood and the process stops at a point $s_*$ with $A_*=h(s_*)\ge c_1r^{1/3}$ and
$$
             |S|\le4 A_*^2\quad\text{on}\quad |s-s_*|\le m A_*^2/r .
$$
Now $|X(s_*)|/r\to1$, $r/A_*\to\infty$, and $r/A_*^3$ is bounded. If along a subsequence the last ratio tends to a positive number, use the fast coordinate $x=A_*(s-s_*)$ in Section 1.1 of [the pitch proof](UniversalPitch.md). Its domains exhaust the line, the scaled stress is bounded by four with magnitude one at zero, and the force vector is frozen and nonzero. The same monotone projection contradiction applies. If $r/A_*^3\to0$, use instead the intermediate time $\tau=(s-s_*)r/A_*^2$ of Section 1.3. The domains again exhaust the line, and averaging gives the same strict decrease of the bounded stress projection wherever the limiting stress is nonzero. This also contradicts the value at zero. These alternatives prove (2).

At a maximum of $|X|$ we have $Q=0$ and $|F|=aR$. Since $a$ has a uniform positive lower bound for noncircular profiles, (2) proves $R=O(A)$ for unbounded radius. Also $\langle k^2\rangle\ge\sqrt{2a}$ and $|k|\le\sqrt2 A$, so $A$ is bounded below. For bounded $A$ the lower bound on $R/A$ follows from $a=\langle kF\rangle\le\sqrt2 AR$. For $A\to\infty$ a subsequence with $R/A\to0$ would have $Y=0$ identically in the slow limit while $|W(0)|=1$ and $Y_\tau=\gamma W/|W|$ near zero. This is impossible.

## The limiting geometry

The preceding bounds give compactness of the rescaled variables by the equations for $Y,W$. We know $b\to0$ and $a\to1$ from the stress bound at rotation bounded away from zero. On the nonzero-stress components let $w=|W|$, $e=W/w$.

Here is a direct verification that the mean speed is constant. Work on any compact subinterval of positive limiting stress. For the fields before passage to the limit use the notation of (3) below. In particular $w$ stays bounded below, $w,e$ have bounded derivatives, $u^2+v^2=1$ and $0\le u\le1$. For every nonnegative integer $j$, direct differentiation gives
$$
 \frac{d}{d\tau}\left(\frac{\varepsilon K^{4j+1}V}{4^j w^{2j+2}}\right)
     =(4j+1)u^{2j}-(4j+3)u^{2j+2}+O_j(\varepsilon).
$$
The quantity differentiated is $O_j(\varepsilon)$ here. Integrating over each fixed subinterval gives convergence of the means of $u^{2j}$ to constants $m_j$, with $m_0=1$ and $m_{j+1}=(4j+1)m_j/(4j+3)$. Hence the mean of $u=\sqrt{u^2}$ also has a limit $\gamma$ independent of the interval and sequence. Indeed the polynomials $p_0=0$, $p_{n+1}(x)=p_n(x)+(x-p_n(x)^2)/2$ converge uniformly to $\sqrt x$ on $[0,1]$. The errors $r_n=\sqrt x-p_n(x)$ satisfy $0\le r_{n+1}\le r_n(1-r_n/2)$, so $r_n\le2/(n+2)$ by induction. Since $u^2\le u\le1$, we have $1/3\le\gamma\le1$.

The means of $v$ and $uv$ tend to zero by integrating the derivatives of $\varepsilon K/w$ and $\varepsilon K^3/(6w^2)$. To pass to a continuous multiplier in each of these mean limits, approximate the multiplier uniformly by constants on a finite partition and use boundedness of $u,v$. This also applies to uniformly convergent multipliers. Thus (3) gives the limiting equations
$$
 Y_\tau=\gamma e,\qquad W_\tau=-(I+e\otimes e)DY/3 .
$$
The limiting generator $D$ is the identity. A useful exact change of variables is
$$
          \Pi=W/\sqrt w,\qquad d\sigma/d\tau=1/\sqrt w.
$$
It yields
$$
          Y_\sigma=\gamma \Pi,\qquad \Pi_\sigma=-DY/3 .
$$
In fact $W_\tau=-(I+e\otimes e)DY/3$ and $w_\tau=-2e\cdot DY/3$, which cancel the extra projection in $\Pi_\sigma$. For the present limit $D=I$, so
$$
        Y=U_1\cos(\sqrt{\gamma/3}\,\sigma)+U_2\sin(\sqrt{\gamma/3}\,\sigma)
$$
for two constant vectors. At a finite endpoint of a component $\Pi$ tends to zero. Its $\sigma$ endpoint must then be finite as well, since a nonzero periodic vector cannot tend to zero at infinity. Conversely infinite $\tau$ requires infinite $\sigma$ since $w\le1$. Independent vectors give an ellipse and no zeros of $\Pi$. Dependent vectors give consecutive turning points of a straight oscillation since $\Pi$ has no interior zero. In both cases $|Y_\tau|=\gamma$.

On a compact subinterval inside $\{W=0,\ |Y|>0\}$, (2) implies $|F|/|X|\to0$ uniformly for the original sequence. Otherwise a smaller fixed relative neighborhood of a violating point would be contained in a slightly enlarged subinterval, contradicting uniform convergence of $W$ to zero there. Since $D\to I$, the unit tangent becomes parallel or antiparallel to $Y$. The sign cannot change on the subinterval by continuity. Passing to the integral of the tangent gives $Y_\tau=\pm Y/|Y|$ with fixed sign on each such interval.

## Exact corrected momenta

We now prove the quantitative estimate in (1). Work on each actual rescaled curve in slow time, with
$$
 \varepsilon=A^{-2},\quad K=k/A,\quad V=k'/A^2,\quad
 w=|W|\le1,\quad e=W/w,\quad u=K^2/(2w),\quad v=V/w
$$
where $w>0$. A dot denotes slow time differentiation. With $J$ the positive quarter rotation, the equations read
$$
 \begin{gathered}
 T=ue-vJe,\qquad N=ve+uJe,\qquad u^2+v^2=1,\quad u\ge0,\\
 \dot Y=T,\qquad \dot W=-(DY\cdot N)N,\quad
 \varepsilon\dot K=V,\quad
 \varepsilon\dot V=-K^3/2-\varepsilon DY\cdot N .
 \end{gathered}                                                       \tag{3}
$$
In particular $|\dot w|\le |Y|$, $|\dot e|\le |Y|/w$. The following two corrections avoid estimates on the fast phase near zero stress,
$$
 R_0=-\frac{\varepsilon KV}{3w^2},\qquad R_1=\frac{\varepsilon K^3}{6w^2}.
$$
Using (3), $|K|\le\sqrt{2w}$ and $|V|\le w$ gives
$$
 |R_i|\le C\varepsilon/\sqrt w,\qquad
 |\dot R_0-(u^2-1/3)|+|\dot R_1-uv|\le C\varepsilon |Y|/w^{3/2}.        \tag{4}
$$

Write $Y=\chi e+\zeta Je$ and $DY=p e+qJe$. Let $J_0=Y\cdot W$ and $H_0=\det(Y,W)/\sqrt w$. Direct differentiation gives
$$
 \begin{aligned}
 \dot J_0&=wu-(2\chi p+\zeta q)/3
          -(\zeta q-\chi p)(u^2-1/3)-(\chi q+\zeta p)uv,\\
 \dot H_0&=V/\sqrt w-b|Y|^2/(3\sqrt w)\\
 &\quad-\big[(\chi q+\zeta p/2)(u^2-1/3)+(\chi p-\zeta q/2)uv\big]/\sqrt w .
 \end{aligned}
$$
For the second identity use $\dot w=-v(pv+qu)$ and $\chi q-\zeta p=b|Y|^2$. Define
$$
 \begin{aligned}
 \mathcal J&=J_0+(\zeta q-\chi p)R_0+(\chi q+\zeta p)R_1,\\
 \mathcal H&=H_0-\varepsilon K/\sqrt w+
          \big[(\chi q+\zeta p/2)R_0+(\chi p-\zeta q/2)R_1\big]/\sqrt w .
 \end{aligned}
$$
The derivatives of the quadratic coefficients are at most $C(|Y|+|Y|^3/w)$. Thus (4) gives
$$
 \begin{aligned}
 |\mathcal J-J_0|&\le C\varepsilon |Y|^2/\sqrt w,\qquad
 |\mathcal H-H_0|\le C\varepsilon(1+|Y|^2/w),\\
 |\dot{\mathcal J}-wu+(2\chi p+\zeta q)/3|
      &\le C\varepsilon (|Y|/\sqrt w+|Y|^3/w^{3/2}),\\
 |\dot{\mathcal H}+b|Y|^2/(3\sqrt w)|
      &\le C\varepsilon (|Y|/w+|Y|^3/w^2).
 \end{aligned}                                                       \tag{5}
$$

## Integrating near small stress

By the first part of (1), $|Y|\le C_0$ uniformly. It suffices to work for large $A$, so we can assume $a\ge0.99$ and $|b|\le0.1$. Fix a sufficiently large constant $K_0$ depending only on the uniform constants above. Set
$$
                 \eta=K_0\varepsilon^{2/3}.
$$
Take $A$ large enough that $0<\eta<1/2$. On any interval where $w\ge\eta$, use the local scale
$$
                 d=\sqrt{w(\tau_0)+|Y(\tau_0)|^2}
$$
at a starting point $\tau_0$. Consider an interval $I$ extending to either side of $\tau_0$ for a length at most $\ell d$ with $0<\ell\le10^{-3}$ fixed. The derivative of $\sqrt{w+|Y|^2}$ is bounded by $3/2$. Thus throughout $I$ this square root is between $0.998d$ and $1.002d$, and the total variation of $w$ is at most $0.002d^2$.

We claim
$$
 \int_I\left(\frac{|Y|}w+\frac{|Y|^3}{w^2}\right)d\tau\le C\,d^2/\eta,\qquad
 \int_I \frac{|Y|^2}{\sqrt w}\,d\tau\ge c_\ell d^2
                  \quad\text{if }|I|=\ell d.                        \tag{6}
$$
The first summand in the upper estimate is immediate since $w\ge\eta$ and $|Y|\le2d$.

If $\min_I w<d^2/32$, throughout the interval $w\le0.034d^2$ and $|Y|^2\ge0.96d^2$. The lower estimate follows. For the other estimate observe that
$$
             2\chi p+\zeta q=a|Y|^2+a\chi^2-b\chi\zeta
                              \ge0.94 |Y|^2 .
$$
The middle error in (5), divided by $d^2$, is at most $C(\varepsilon/\eta+\varepsilon d/\eta^{3/2})$. Since $d$ is uniformly bounded, this is at most $0.05$ by taking $K_0$ sufficiently large and then $\varepsilon$ small. Therefore $\dot{\mathcal J}\le-0.2d^2$ throughout. Also $|\mathcal J|\le Cdw$ by (5), using $\varepsilon d/w^{3/2}\le C/K_0^{3/2}$. Change variable to the strictly monotone $\mathcal J$. This gives
$$
 \int_I \frac{|Y|^3}{w^2}\,d\tau
 \le C d\int_{\mathbb R}\min\{\eta^{-2},d^2/t^2\}\,dt
 \le C d^2/\eta .
$$

If instead $w\ge d^2/32$ everywhere on $I$, the integral of $|Y|^3/w^2$ is at most a constant, which suffices since $d^2\ge\eta$. For a full interval use (4) and $u\ge u^2$,
$$
      \int_I u\,d\tau \ge |I|/3-C\varepsilon/d .
$$
Here the boundary terms have size $O(\varepsilon/d)$ and the integrated error has the same bound. Since $\varepsilon/d^2\le\varepsilon/\eta\to0$, the integral is at least $0.3|I|$ for small $\varepsilon$. The variation of $e$ is at most $64\ell$ by (3). Hence
$$
         \int_I \dot Y\cdot e(\tau_0)\,d\tau
                \ge (0.3-64\ell)|I|\ge0.2|I|.
$$
At least one endpoint has $|Y|\ge0.1\ell d$. By $|\dot Y|=1$ a subinterval of length $0.05\ell d$ has $|Y|\ge0.05\ell d$. As $\sqrt w\le2d$, this proves (6).

## The pitch estimate

Consider the component of $w>\eta$ containing a point with $w=1$. Use its two finite endpoints if they exist, truncating any infinite end arbitrarily far out. Starting from the maximum, subdivide in each direction into the full intervals of (6), with at most one shorter interval at the end. The lengths of full intervals are bounded below by $\ell\sqrt\eta$. On the resulting total interval $I_*$ put
$$
                  G_*=\int_{I_*}|Y|^2/\sqrt w\,d\tau .
$$
By (6), summing $d^2$ over the pieces gives at most $C(G_*+1)$, the constant accounting for the two possible short pieces. Thus (5) implies
$$
        \frac{|b|}{3}G_*
          \le |\Delta\mathcal H| + C(\varepsilon/\eta)(G_*+1).        \tag{7}
$$
At a finite endpoint $w=\eta$, so $|\mathcal H|\le C(\sqrt\eta+\varepsilon/\eta)$. At a truncated infinite end it is uniformly bounded, and $G_*\to\infty$ as the truncation recedes, by the full-interval estimate and $d^2\ge\eta$. If both endpoints are finite, $G_*$ has a fixed positive lower bound. Indeed one may choose $\ell$ small enough depending only on $C_0$ that the first full interval in either direction from the maximum has $w\ge1/2$ by $|\dot w|\le C_0$. Apply (6) there with $d\ge1$.

It follows in all cases that
$$
                |b|\le C(\sqrt\eta+\varepsilon/\eta)
                     \le C'\varepsilon^{1/3}= C'A^{-2/3}.
$$
If $w$ is uniformly bounded below by $\delta>0$, repeat (6)–(7) with a fixed $\eta<\min(\delta,1/2)$ and both ends infinite. This gives $|b|\le C_\delta\varepsilon$, the asserted stronger estimate.
