# Exponential decay of the pitch away from stress zeros

The assumption of a lower stress bound in [the small-pitch estimates](SmallPitchLimits.md) allows a stronger conclusion.

**Theorem.** For each $\delta>0$ there are constants $c_\delta,C_\delta>0$ such that every noncircular periodic support with
$$
 A^2=\max |S|,\qquad \min |S|\ge\delta A^2,\qquad
 S=(k^2/2)T+k'N
$$
satisfies
$$
                       |b|\le C_\delta e^{-c_\delta A^2}
$$
in the normalization $a^2+b^2=1$, $a>0$. The same statement holds for the pitch in the dilation-one normalization, after adjusting constants by [the universal bound](UniversalPitch.md). The constants are independent of the period.

The mechanism is a cancellation in every algebraic order at zero rotation. The slow averaged motion has an angular momentum. Reversibility makes every correction to its averaged derivative odd in the radial component of position. A second symmetry removes one resonant constant. We give the recursion and the estimates explicitly.

## The fast variable and the differential operator

Use the scaling and notation (3) in [SmallPitchLimits.md](SmallPitchLimits.md). In particular $\varepsilon=A^{-2}$, $Y=X/A$, $W=S/A^2$, $w=|W|$, $e=W/w$, $\tau=s/A$, $\chi=Y\cdot e$, $\zeta=Y\cdot Je$. We have $\delta\le w\le1$ and $|Y|\le C$. Let $p=a\chi-b\zeta$, $q=b\chi+a\zeta$. For the unit oscillator choose a phase origin at its maximum,
$$
 U''=-U^3/2,\qquad U(0)=\sqrt2,\quad U'(0)=0.
$$
Its phase curve $U'^2+U^4/4=1$ is a smooth oval with nonzero velocity. Hence it is parametrized once over a finite period $P$. Uniqueness gives $U(-\phi)=U(\phi)$ and $U(\phi+P/2)=-U(\phi)$. Let $u=U^2/2$, $v=U'$ and choose the phase $\phi$ modulo $P$ by
$$
                  K=\sqrt w\,U(\phi),\qquad V=w v(\phi).
$$
This gives smooth phase coordinates everywhere with $w>0$. With $L=pv+qu$ the exact differential equations are
$$
 \begin{aligned}
 \dot\chi &= u-\zeta uL/w, & \dot\zeta&=-v+\chi uL/w,\\
 \dot w&=-vL, &\dot\phi&=\sqrt w/\varepsilon+U L/(2w).
 \end{aligned}                                                        \tag{1}
$$
The phase equation follows by differentiating $K=\sqrt w U$ where $v\ne0$. At $v=0$ use the derivative of $V=w v$ and $U''=-U^3/2$ to get the same equation. The variables $\chi,\zeta,w$ and the circular phase are periodic over a support period. For example $\chi=u Q/A+v P_{\rm n}/A$ and $\zeta=-v Q/A+u P_{\rm n}/A$ in terms of $Q=X\cdot T$, $P_{\rm n}=X\cdot N$.

Write differentiation as $\varepsilon^{-1}\sqrt w\,\partial_\phi+\mathcal L_b$, with $\mathcal L_b$ the remaining vector field in (1). A bar denotes phase average at fixed $\chi,\zeta,w$. On functions independent of phase the average vector field has coefficients
$$
       \overline{\dot\chi}=\gamma-\zeta q/(3w),\qquad
       \overline{\dot\zeta}=\chi q/(3w),\qquad
       \overline{\dot w}=-2p/3,\qquad \gamma=\overline u>0,
$$
since $\overline{uv}=\overline v=0$ and $\overline{u^2}=1/3$ by integration of the oscillator equation. For
$$
                  H=-\zeta\sqrt w,\qquad
                  E=w+(\chi^2+\zeta^2)/(3\gamma),
$$
one obtains
$$
       \overline{\mathcal L_b H}=-\frac{b}{3\sqrt w}(\chi^2+\zeta^2),
       \qquad \overline{\mathcal L_0 E}=0.                           \tag{2}
$$
Here $\mathcal L_0$ has $a=1$. In particular for any phase-independent polynomial expression $B(E,H,w)$ with smooth dependence on $w>0$,
$$
              \overline{\mathcal L_0 B}=-\tfrac23\chi\,\partial_w B
                     \quad\text{at fixed }E,H .                     \tag{3}
$$

## Cancellation at all orders

We construct smooth periodic functions $h_n$, starting from $h_0=H$, such that
$$
 \sqrt w\,\partial_\phi h_n=-\mathcal L_0 h_{n-1},\qquad
 \overline{\mathcal L_0 h_n}=0 .                                     \tag{4}
$$
The differential identity is imposed for $n\ge1$, and the mean identity holds also for $n=0$.

Consider the two involutions
$$
 \mathcal R(\chi,\zeta,w,\phi)=(-\chi,\zeta,w,-\phi),\qquad
 \mathcal S(\chi,\zeta,w,\phi)=(\chi,-\zeta,w,\phi+P/2).
$$
For $b=0$, $\mathcal L_0$ anticommutes with pullback by $\mathcal R$ and commutes with pullback by $\mathcal S$, as follows term by term in (1). The same is true of $\partial_\phi$. We keep each $h_n$ even under $\mathcal R$ and odd under $\mathcal S$, as is $H$.

Use the algebra of polynomials in $\chi,\zeta$ with Laurent powers of $\sqrt w$ and smooth periodic coefficients in $\phi$. A useful unique representation consists of sums of
$$
                 c(\phi)\chi^i E^r H^s w^\alpha ,
         \qquad i=0,1,\quad r,s\ge0,\quad 2\alpha\in\mathbb Z .
$$
Indeed $\zeta=-H/\sqrt w$ and $\chi^2=3\gamma(E-w)-H^2/w$. Uniqueness follows by separating even and odd powers of $\chi$ and using that for fixed $w$, the allowed pairs $E,H$ contain an open set. Give $\chi,\zeta$ degree one and $w,E,H$ degree two. The operator $\mathcal L_0$ lowers degree by one, and $h_n$ will be homogeneous of degree $2-2n$.

Suppose $h_{n-1}$ has been constructed. Take the unique periodic phase primitive $\tilde h_n$ of $-\mathcal L_0h_{n-1}/\sqrt w$ with zero mean. It exists by (4) and has the required two symmetries by uniqueness. Now $\overline{\mathcal L_0\tilde h_n}$ is odd in $\chi$, odd in $\zeta$, and has degree $1-2n$. In the displayed representation it must therefore have the form
$$
            \overline{\mathcal L_0\tilde h_n}
                   =\chi\sum_{r,s} c_{rs}E^r H^s w^{-n-r-s},
                  \qquad s\ \text{odd}.
$$
By (3), set
$$
 h_n=\tilde h_n+
          \frac32\sum_{r,s}\frac{c_{rs}}{1-n-r-s}\,E^r H^s w^{1-n-r-s}.
$$
Every denominator has absolute value at least $n$ because $s\ge1$. This is the purpose of the second symmetry. The added term has the required parity and cancels the phase average exactly. The recursion is proved without division by $\chi$ or $H$ at any point of the actual orbit.

## Factorial estimates

Here are details to control the cost of repeated changes of variables. For a sum in the unique representation let $\|\cdot\|_0$ be the sum of the supremum norms of its coefficients, and let $\|\cdot\|_1$ additionally count the supremum norms of their first phase derivatives. These norms are on the coefficient list. They do not take a supremum over an unbounded physical domain.

For a monomial set its size to $1+i+r+s+|\alpha|$. Applying $\mathcal L_b$ to a monomial with coefficient $c$ increases its size by at most a fixed additive constant and produces terms whose total coefficient norm of order zero is at most
$$
             C(1+i+r+s+|\alpha|)\big(\sup|c|+\sup|c'|\big).
$$
Indeed (1) has fixed polynomial coefficients in $\chi,\zeta,\sqrt w,1/\sqrt w$ with bounded phase functions. The same holds for the derivatives of $\chi,E,H,w$ along $\mathcal L_b$. By the product rule only one factor is differentiated per term, with coefficient $i,r,s$ or $\alpha$, or the phase derivative falls on $c$. Multiplication by one fixed polynomial requires reducing at most a fixed number of copies of $\chi^2$, since $i\le1$. Each reduction uses the displayed three-term identity. In particular this bound does not involve expanding a high power of $E$ or $H$. It is uniform in $a,b$.

The zero-mean primitive has coefficient norm of order one bounded by $(2P+1)$ times the order-zero norm of its right-hand side, by integration over a period. Multiplication by $w^{-1/2}$ increases size by at most one. In the averaged correction the indices $r,s$ are unchanged and the exponent of $w$ increases by one. It follows by induction that each monomial in $h_n$ and $\tilde h_n$ has size at most $C(n+1)$. Thus for a fixed $C$ independent of $n\ge1$,
$$
 \|\tilde h_n\|_1\le C n\|h_{n-1}\|_1,\qquad
 \|h_n-\tilde h_n\|_1\le\frac{3}{2n}\|\mathcal L_0\tilde h_n\|_0
                          \le C\|\tilde h_n\|_1 .
$$
This proves $\|h_n\|_1\le C^{n+1}n!$. On the present compact physical range, each monomial without its coefficient is bounded by $C_\delta^{n+1}$. Also the coefficients of $\mathcal L_b-\mathcal L_0$ carry a factor bounded by a constant times $|b|$ because $1-a\le b^2$. Enlarging a constant $M=M(\delta)$ yields pointwise bounds for every $n\ge0$,
$$
 |\mathcal L_0 h_n|\le M^{n+1}(n+1)!,\qquad
 |(\mathcal L_b-\mathcal L_0) h_n|\le |b|M^{n+1}(n+1)! .             \tag{5}
$$

## The remaining signed drift

Set $D_b=\mathcal L_b-\mathcal L_0$. Choose a zero-mean periodic phase function $p_b$ by
$$
           \sqrt w\,\partial_\phi p_b=-D_bH+\overline{D_bH}.
$$
The right side divided by $\sqrt w$ has bounded first derivatives of size $O_\delta(|b|)$ on the compact physical range, so $|\mathcal L_b p_b|\le C_\delta |b|$. For sufficiently small $\varepsilon$ take
$$
          N=\lfloor(4M\varepsilon)^{-1}\rfloor,\qquad
          I=\sum_{n=0}^N \varepsilon^n h_n+\varepsilon p_b.
$$
By (2) and (4),
$$
 \dot I=-b\frac{|Y|^2}{3\sqrt w}+\varepsilon^N\mathcal L_0 h_N+
              \sum_{n=1}^N\varepsilon^n D_b h_n+\varepsilon\mathcal L_b p_b .
$$
The numerical majorants $\varepsilon^n M^{n+1}(n+1)!$ have successive ratio $\varepsilon M(n+2)\le1/2$ until the last term. Hence (5) bounds the remainder after the signed term by $C_\delta(e^{-c_\delta/\varepsilon}+\varepsilon |b|)$.

Average over one support period in slow time. The left side has mean zero because $I$ is single valued in the phase and all four arguments return. To bound the drift from below use
$$
 \left\langle |Y|^2/\sqrt w\right\rangle
     \ge\left\langle |Y|^2\right\rangle
     \ge\left\langle wu\right\rangle
     \ge\delta\left\langle u^2\right\rangle .
$$
The middle inequality follows by averaging $\frac{d}{d\tau}(W\cdot Y)=wu-(DY\cdot N)(Y\cdot N)$. By (4) of [the small-pitch estimates](SmallPitchLimits.md), $\langle u^2\rangle=1/3+O_\delta(\varepsilon)$. This is at least $1/4$ for small $\varepsilon$. Absorbing the term $C_\delta\varepsilon |b|$ gives the asserted exponential estimate. Bounded $A$ are covered by increasing the constant.

The proof permits cancellation of the drift at exponentially small nonzero pitch. It makes no assertion that such solutions exist or that their pitch must vanish exactly.
