# Decay of bending energy by averaging over arclength

**Theorem.** For every smooth global free elastic flow of a closed immersed planar curve,
$$
                 E(t)=\tfrac12\int k^2\,ds\longrightarrow0.
$$
In particular $L(t)\to\infty$ by total absolute curvature. The argument uses a family of geometric integrals $J_r$, with the same bound on their time derivatives at every length scale $r$. It gives no fourth-root upper bound for length. The stronger [power estimates](PowerBound.md) use Section 5. That article also describes the extent of the Lean verification.

Write $T,N$ for the unit tangent and left normal, $e=k^2/2,\ p=k_s,\ F=k_{ss}+k^3/2,\ D=\int F^2\,ds$, and
$$
             W=eT+pN,\quad S=|W|,\qquad W_s=FN .
$$
The velocity is $-FN$ in material coordinates. All spatial integrals without specified range in a global quantity are over one arclength period. All convolutions and pointwise estimates use the full periodic lift to the real line. Constants below are absolute, independent of the period.

## 1. Construction and exact cancellation

On an interval with $S>0$ use $z=k/\sqrt{2S},\ w=p/S,\ \xi=W/S$. Thus
$$
 z^4+w^2=1,\qquad T=z^2\xi-w\,J\xi,
$$
where $J$ rotates by a positive right angle. If $F=0$ then $W$ is constant, and $(z,w)$ follows the smooth nonvanishing vector field $V=(w/\sqrt2,-\sqrt2 z^3)$ at speed factor $\sqrt S$. Let $P_0$ be the period of this field on its compact oval, and $b_0\in(0,1)$ the time average of $z^2$. The time average of $w$ vanishes by the first differential equation. On the resulting unforced profiles the mean of $(e,T)$ is $(b_0 S,b_0\xi)$.

Choose a smooth function $b(B)$ of a vector in the closed unit disk, equal to $|B|$ in a neighborhood of $|B|=b_0$, with $b_0/2\le b(B)\le2$. Choose smooth $0\le\chi\le1$ equal to zero for arguments at most one and to one for arguments at least two. Put
$$
 f(a,B)=a\chi(a/b(B)),\qquad a_-=b_0/2,\qquad a_+=4 .
$$
For $a\ge0$, the function satisfies $0\le f\le a$, vanishes for $a\le a_-$, and equals $a$ for $a\ge a_+$. Its first and second derivatives are bounded. The expression $H=f-a f_a-B\cdot f_B$ is bounded, and vanishes identically near $|B|=b_0$ by homogeneity.

Fix $\sigma=a_-/8$. Take a smooth even probability density $\rho>0$ whose Fourier transform in angular frequency is supported in
$$
       (-2\pi\sqrt{\sigma}/P_0,\,2\pi\sqrt{\sigma}/P_0).
$$
Require in addition
$$
 c(1+|u|)^{-20}\le\rho(u),\qquad
 \rho(u)+|\rho'(u)|+|\rho''(u)|\le C(1+|u|)^{-20}.
$$
For example, normalize the sum of $(\sin(\epsilon u)/(\epsilon u))^{20}$ and its translates by $\pm\pi/(2\epsilon)$, taking $20\epsilon$ smaller than the frequency cutoff. The Fourier support follows from the integral representation of a sinc as the average of exponentials. The two complementary phases have no common zeros and give the lower bound.

At unit scale write
$$
   A=\rho*e,\quad B=\rho*T,\qquad J_1=\int f(A,B)\,ds .
$$
On every unforced profile of constant stress $S\ge\sigma$ the convolution kills all nonzero harmonics. Hence $A=b_0S,\ B=b_0\xi$, and $H(A,B)=0$. For $S\le\sigma$ we have $A\le\sigma$, so $f$ and its derivatives vanish. This choice of the integrand cancels the first variation on all unforced profiles.

## 2. First variation

Write $P=f_a(A,B),\ Q=f_B(A,B)$, and put a bar over a function for convolution with $\rho$. The material identities
$$
 \partial_t ds=kF\,ds,\quad
 \partial_t(e\,ds)=(-F^2+(pF-kF_s)_s)\,ds,\quad
 \partial_t(T\,ds)=-(FN)_s\,ds
$$
give
$$
 J_1'=-\int\bar P F^2\,ds+\int R F\,ds,\qquad
 R=-2p\bar P_s-k\bar P_{ss}+\bar Q_s\cdot N+kC(x),                    \tag{1}
$$
where $x$ denotes the evaluation point and
$$
 C(x)=f(A(x),B(x))+
 \iint_{x\ {\rm between}\ y,s}
 {\rm sgn}(s-y)\rho'(s-y)\big[P(s)e(y)+Q(s)\cdot T(y)\big]\,dy\,ds .    \tag{2}
$$
Indeed the time derivative of the signed arclength from label $y$ to label $s$ is $\int_y^s kF\,dx$ on the lift, giving the double integral after interchanging integrations. To put the outer integral in $x$ over one period, partition its lift into periods and translate all variables by the same multiple of the period. Kernel decay justifies these interchanges and differentiation on any compact time slab. For the flux in the second material identity, integration by parts gives $-\bar P_s pF+\bar P_s k F_s$, and a second integration gives the first two terms of $R F$.

For any constant scalar $P_*$ and vector $Q_*$, their contribution to the double integral in (2) equals $-P_* A(x)-Q_*\cdot B(x)$. This follows by integrating first in $s$ over the half-line across $x$ from $y$. In particular one may replace $f$ by $H$ and subtract $P(x),Q(x)$ from the integrand coefficients. One may also subtract $1,0$, replacing $f$ by $f-A$.

## 3. Uniform pointwise estimate

Fix $x=0$ by translation. Let
$$
 h=S(0),\qquad d=\sup_{l>0}\frac1{2l}\int_{-l}^l |F(y)|\,dy .
$$
We prove
$$
                              |R(0)|\le C d.                           \tag{3}
$$
The case $d=0$ follows immediately from the unforced calculation. In all cases
$$
 |W(y)-W(0)|\le2d|y|,\quad e(y)\le h+2d|y|,\quad
                  |p(0)|\le h,\quad |k(0)|\le\sqrt{2h}.              \tag{4}
$$

**A crude estimate.** All derivatives of barred coefficients in (1) are bounded by constants, since $P,Q$ are bounded. For (2) subtract $1,0$. Then $|f-A|\le a_+$. For fixed $s$, the absolute inner integral of the remainder is at most a constant. Indeed $|\rho'|\le C\rho$, and either $P(s)-1=Q(s)=0$ or $A(s)\le a_+$. Another upper bound is $C(1+h+d)(1+|s|)^{-18}$ by (4), since $|s-y|=|s|+|y|$ on the integration domain. Integrating the lesser bound gives
$$
 |C(0)|\le C(1+h+d)^{1/18}.
$$
Consequently (3) holds whenever $d\ge c_1(1+h)$ for any fixed $c_1>0$, with a constant depending on $c_1$.

**Large $h$.** On $[-h/(16d),h/(16d)]$ the stress magnitude is between $7h/8$ and $9h/8$. On any subinterval of length $1/\sqrt h$ there, the average of $e$ is at least $c h$. To see this, change variables to length $\sqrt h\,s$ and curvature $k/\sqrt h$. In the resulting unit interval the curvature is uniformly Lipschitz and the stress is between $7/8$ and $9/8$. If the averaged squared curvature could tend to zero the curvature would tend uniformly to zero, forcing its derivative to have absolute value at least $1/2$ and constant sign, a contradiction.

For $h\ge h_*$ with a sufficiently large fixed $h_*$, and $d\le h/64$, it follows that $A(s)\ge a_+$ on $|s|\le l=h/(32d)$. Indeed the unit interval starting at $s$ lies inside the preceding larger interval, contains full subintervals of the indicated length covering at least half of it, and the convolution kernel has a fixed positive lower bound there in relative coordinates. Thus $P=1,\ Q=0$ on $[-l,l]$. The three barred derivatives in (1) are bounded by $C(1+l)^{-19}$. In (2), after subtracting $1,0$, only $|s|>l$ contributes. The preceding tail estimate gives
$$
 |C(0)|\le C(1+h+d)(1+l)^{-17}.
$$
Interpolating the two bounds for the inner integral instead, with exponent $1/4$ on the decaying one, gives the stronger bound for large $h$
$$
 |C(0)|\le C(1+h+d)^{1/4}(1+l)^{-7/2}.
$$
This proves (3), since $\sqrt h\,h^{1/4}(d/h)^{7/2}\le d$ in this range. When $d>h/64$ use the crude estimate.

**Small $h$.** Suppose $h\le\sigma$ and $d$ is sufficiently small. Then
$$
 A(s)\le h+2d\left(|s|+\int |u|\rho(u)\,du\right),
$$
so $P=Q=f=0$ for $|s|\le c/d$ for a fixed $c>0$. Directly in (2) the tail is $O(d^{17})$ and each barred derivative is $O(d^{19})$. This proves (3). For larger $d$ use the crude estimate.

**Compact stress range.** It remains to treat $\sigma\le h\le h_*$ with $d$ sufficiently small. Let $(e_*,T_*)$ denote the unforced solution with the same initial curvature, curvature derivative and tangent at zero. Then
$$
 |e(y)-e_*(y)|+|T(y)-T_*(y)|\le C d(|y|+|y|^2)                    \tag{5}
$$
on the whole line. To prove it first take $|y|\le\sigma/(4d)$. By (4) the stress stays in a compact positive interval. Direct differentiation gives
$$
 (z,w)_s=\sqrt S\,V(z,w)+\frac{F}{S}(-zw/2,1-w^2),\qquad
 \xi_s=\frac F S(N-w\xi).
$$
The time coordinate of $V$ is a smooth circle coordinate modulo $P_0$ with bounded differential. Lift it along this interval. Its derivative differs from $\sqrt h$ by at most $C(d|y|+|F(y)|)$. Integrating and using the definition of $d$ bounds the discrepancy from the unforced phase by $C d(|y|+|y|^2)$, and the unit stress direction changes by at most $C d|y|$. The smooth periodic expression of the oval in its time variable gives (5). Outside this interval (4) and boundedness of the unforced functions suffice.

By the kernel moments and Section 1,
$$
 |A(s)-b_0 h|+|B(s)-b_0\xi(0)|\le C d(1+s^2).
$$
The same error bound holds for $P,Q$ relative to their constant unforced values. Consequently the three barred derivatives at zero are $O(d)$, and $H(A(0),B(0))=O(d)$. Use (2) with $P(0),Q(0)$ subtracted. The remaining double integral is bounded by
$$
 C d\iint_{sy\le0}(1+|s|+|y|)^{-20}(1+s^2)(1+|y|)\,dy\,ds=O(d).
$$
This completes (3).

## 4. Decay

The centered maximal operator on a periodic lift satisfies $\int d(x)^2\,dx\le C\int |F|^2\,dx$ over one period, uniformly in the period. Indeed radii at most one period are covered by the usual real-line maximal inequality applied to three adjacent periods, and for larger radii use twice the mean of $|F|$. Hence (1), (3) and Cauchy–Schwarz imply
$$
                         |J_1'|\le C D .
$$
For $r>0$ set $\rho_r(u)=r^{-1}\rho(u/r)$ and
$$
        J_r=\int r^{-2} f(r^2\rho_r*e,\rho_r*T)\,ds .
$$
Rescale lengths by $1/r$ and time by $1/r^4$. Under this rescaling the new unit functional is $r J_r$, and the new $D$ is $r^5D$. Thus
$$
                  |J_r'|\le C D\qquad\text{for every }r>0.              \tag{6}
$$
At a fixed time $t_0$, choose $r$ so large that $J_r(t_0)=E(t_0)$. This is possible since the kernel is bounded below on the unit interval and $r^2(\rho_r*e)$ tends uniformly to infinity with $r$, by periodicity and the positivity of total bending energy.

For completeness, $E'=-D$ implies there are escaping times $t_i$ with $D(t_i)\to0$. On these slices $\|k\|_\infty\to0$. Here is a direct argument independent of global regularity estimates. Otherwise there are points with $S\ge c>0$. On the lift the stress at any point within a fixed distance of such a point differs by $o(1)$ by Cauchy–Schwarz, since $L$ is bounded below by $2\pi^2/E(0)$ by the total curvature theorem. If $L(t_i)\to\infty$ on a subsequence, the unit-interval argument of the large-stress case, in intervals of length $1/\sqrt{S}$ with $S$ evaluated at the chosen point, gives an average of $e$ bounded below by $c'>0$ on arbitrarily long fixed intervals. This contradicts $E(t_i)\le E(0)$. If the lengths stay bounded on a subsequence, then $W$ is uniformly close to one constant vector along the whole curve. Since $\int T\,ds=0$, this gives $E=\int W\cdot T\,ds=o(1)$, contradicting $EL\ge 2\pi^2$.

For the fixed $r$, we therefore have $J_r(t_i)=0$ for all large $i$, by the small-argument cutoff. Integrating (6) gives
$$
                E(t_0)\le C(E(t_0)-E_\infty).
$$
Letting $t_0\to\infty$ proves the claim.

## 5. A localized version of the first variation estimate

For $u>0$ put $m(u)=\min(u,1/u)$. Write
$$
 d^\#(x)=\sup_{l>0}\frac{1}{1+l}\frac1{2l}\int_{x-l}^{x+l}|F(y)|\,dy.
$$
The estimate needed for summing over scales is
$$
 |R(x)|\le C m(A(x))^{1/100} d^\#(x),\qquad
 (\bar P(x)-1)_+\le C m(A(x))^{1/100}.                               \tag{7}
$$
All quantities here are still at unit scale. Fix $x=0$, let $h=S(0)$, and in this section write $d=d^\#(0)$. In place of (4) we have
$$
      |W(y)-W(0)|\le2d|y|(1+|y|),\qquad e(y)\le h+2d|y|(1+|y|).       \tag{8}
$$
If $d=0$ the claim follows by exact cancellation. The two-sided kernel bounds give
$$
 c(1+|s|)^{-20} A(0)\le A(s)\le C(1+|s|)^{20} A(0).                 \tag{9}
$$
Let $K=m(A(0))^{-1}\ge1$. For $K$ above a fixed threshold there is an interval $|s|\le l_0=c_2 K^{1/20}$ on which the coefficients must be constant, by (9). If $A(0)$ is large then $A(s)\ge a_+$, and the coefficients are $1,0$. If $A(0)$ is small then $A(s)\le a_-$, and the coefficients are $0,0$. Here $c_2>0$ is fixed sufficiently small. For bounded $K$ put $l_0=0$, so in every case $1+l_0\ge c K^{1/20}$. This proves the second bound of (7) by the kernel tail, since $P\le1$ on the indicated interval when $l_0>0$.

Suppose first that $d\ge c_1(1+h)$ with a fixed $c_1>0$. The three barred derivatives at zero are bounded by $C(1+l_0)^{-19}$. For (2) use $1,0$ as the subtracted pair if $l_0=0$ or the constant values are $1,0$. In the case $l_0=0$, the term $f-A$ is bounded. If $l_0>0$ and the constant values are $1,0$, that term vanishes. On $|s|>l_0$, (8) gives an absolute bound $C(1+h+d)(1+|s|)^{-17}$ for the inner integral, in addition to the constant bound from Section 3. Interpolation with exponent $1/4$ on the decaying bound gives
$$
                   |C(0)|\le C(1+h+d)^{1/4}(1+l_0)^{-13/4}.          \tag{10}
$$
If the constant values are $0,0$, the direct integral with these values subtracted has no constant bound on its inner integral when $A(s)$ is large. To cover this case observe that $A(0)\le a_-$ and use (9) only for the location of the vanishing interval. A different integration in (2) supplies the needed bound, as follows.

### The zero-coefficient case

When $P=Q=0$ on $[-l,l]$ and $f(A(0),B(0))=0$, the contribution involving $Q$ is bounded by $C(1+l)^{-18}$. For the $P$ term, $|s-y|=|s|+|y|$ and $|P|\le C$ give
$$
 \left|\iint {\rm sgn}(s-y)\rho'(s-y)P(s)e(y)\,dy\,ds\right|
 \le C\int_{\mathbb R}(1+l+|y|)^{-19}e(y)\,dy .
$$
Apply Hölder with exponents $4/3,4$ to bound the last integral by
$$
 \left(\int(1+|y|)^{-20}e(y)\,dy\right)^{3/4}
 \left(\int(1+l+|y|)^{-16}e(y)\,dy\right)^{1/4}
 \le C A(0)^{3/4}(1+h+d)^{1/4}(1+l)^{-13/4}.
$$
The first factor uses the lower kernel bound, and the second uses (8). Thus (10) holds in this case as well, with $l=l_0$. In the entire range $d\ge c_1(1+h)$, multiplying (10) by $\sqrt{2h}$ and using the barred derivative bounds proves the first estimate of (7).

### Stress ranges when $d$ is smaller

For $h\ge h_*$ and $0<d\le c_3h$, choose $l_1=c_4\sqrt{h/d}$ with $c_4$ small and $c_3$ small enough that $l_1\ge2$. On $[-2l_1,2l_1]$, (8) implies that the stress magnitude lies in $[7h/8,9h/8]$. The large-stress argument of Section 3 gives $P=1,\ Q=0$ on $[-l_1,l_1]$, increasing $h_*$ by a fixed amount if necessary. Thus both this interval and the interval of radius $l_0$, when nonempty, have the same constant values. Use (10) and the derivative bounds with $l=\max(l_0,l_1)$ in place of $l_0$. They yield
$$
  |R(0)|\le C\big[h(1+l)^{-19}+h^{3/4}(1+l)^{-13/4}\big]
            \le C d(1+l_0)^{-5/4}.
$$
Here $(1+l)^{-2}\le C d/h$ and $h_*\ge1$.

For $h\le\sigma$ and sufficiently small $d>0$, now (8) gives $A(s)\le h+C d(1+s^2)$. Hence $f=P=Q=0$ on the interval of radius $l_1=c_5/\sqrt d$, with fixed small $c_5>0$. Use the zero-coefficient bound above with $l=\max(l_0,l_1)$, together with the derivative bounds. This gives $|R(0)|\le C d(1+l_0)^{-5/4}$ again.

Finally, for $\sigma\le h\le h_*$ and sufficiently small $d$, the proof of (5) gives the bound $C d(|y|+|y|^2+|y|^3)$ in place of its right-hand side. Indeed use the phase comparison through $|y|\le c/\sqrt d$, where (8) keeps the stress in a compact positive interval. The accumulated force there is at most $2d|y|(1+|y|)$. Outside, (8) suffices. As before the polynomial error integrates against every kernel used, including the double integral in (2), and yields $|R(0)|\le C d$. In this case $A(0)=b_0 h+O(d)$ is bounded above and away from zero. All remaining cases have $d\ge c_1(1+h)$ for some sufficiently small fixed $c_1>0$, as treated above. Since $(1+l_0)^{-5/4}\le C K^{-1/16}$, these estimates prove (7).

## 6. Summability at a fixed time

At a physical scale $r$ write $A_r=r^2\rho_r*e$ and
$$
 d_r^\#(x)=\sup_{l>0}\frac1{1+l/r}\frac1{2l}\int_{x-l}^{x+l}|F(y)|\,dy .
$$
Let $P_r=f_a(A_r,\rho_r*T)$ and $R_r$ be the residual normalized by
$$
 J_r'=-\int(\rho_r*P_r)F^2\,ds+\int R_r F\,ds.
$$
Explicitly $R_r$ is $r^{-3}$ times (1)'s residual on the flow rescaled by $1/r$ in space and $1/r^4$ in time. Thus (7) becomes
$$
 |R_r|\le C m(A_r)^{1/100}d_r^\#,\qquad
 (\rho_r*P_r-1)_+\le C m(A_r)^{1/100}.
$$
For $r'\ge r$, the two-sided bounds on $\rho$ imply $A_{r'}(x)\ge c(r'/r) A_r(x)$. Along dyadic radii the sum $\sum_r m(A_r(x))^{1/100}$ is uniformly bounded. Indeed split about the first dyadic radius at which $A_r(x)\ge1$, using the growth comparison both forward from this radius and backward from its predecessor. These two radii exist since $A_r(x)\to0$ as $r\to0$ and $A_r(x)\to\infty$ as $r\to\infty$. Since $d_r^\#$ is bounded by the ordinary centered maximal function of $|F|$, we conclude
$$
     \sum_{j\in\mathbb Z}\big((E-J_{2^j})'\big)_+\le C D .
$$
In particular the total over all dyadic scales of all positive variations of $E-J_{2^j}$ after any time $t_0$ is at most $C E(t_0)$.
