# Counting all crossings in the nondegenerate regime

Use the hypotheses of [ThreeShapes.md](ThreeShapes.md) except that any fixed $\delta>0$ is allowed. For a primitive high-stress closed similarity profile with absolute turning number $N\ge1$ fixed, $2M$ inflections and $\min |S|\ge\delta A^2$, the number of distinct self-intersections is exactly
$$
                              M(N-1).
$$
Every intersection is a transverse double point. There is no symmetry assumption. The assertion holds for all sufficiently large $A$ depending on $N,\delta$. In particular one obtains the same count for all three symmetric shapes there.

The main difficulty occurs at even $N$. The leading-order arcs for two opposite phases have a common tangent at their inflections. A nonzero next-order displacement makes each such contact into one transverse crossing. We compute this displacement by a single angle difference.

## 1. Matching turns to second order

Choose the positive orientation. Use $\varepsilon=A^{-2}$ and $h=\varepsilon\phi$ as slow time. By [ThreeShapes.md](ThreeShapes.md), $\gcd(M,N)=1$. Write
$$
 Q=MP/N,\qquad H=\varepsilon Q .
$$
The geometric period in phase units is $NQ$. Along any sequence under consideration pass to a subsequence for which the limiting slow motion is a nondegenerate oscillator traversed $N$ times. The number $H$ tends to its period $p$ in the $h$ clock. Write the full slow variables as $Z=(Y,w,\psi)$, with $Y=X/A$, $e=e^{i\psi}=S/|S|$, $\Pi=\sqrt w\,e$ and $x+iy=Y/\Pi$. The direction angle can be taken modulo $2\pi$ or lifted locally.

By [exponential smallness of the rotation rate](ExponentialPitch.md), terms containing the rotation rate can be put in a remainder of arbitrarily high algebraic order. The equations in $h$ are, up to these errors,
$$
 \frac{dZ}{dh}=
 \left(\frac{e(u-iv)}{\sqrt w},-vL,-uL/w\right)
 \left(1+\frac{\varepsilon UL}{2w}\right)^{-1},
 \qquad L=xv+yu,\quad u=U^2/2,\quad v=U'.
$$
Here $U''=-U^3/2$, $U(0)=\sqrt 2$, $U'(0)=0$, with period $P$. Write the first three coefficients of the right side as $f_0+\varepsilon f_1+\varepsilon^2 f_2$. Write $\gamma=\overline u$ for the phase mean and let $r'=u-\gamma$, $\overline r=0$ with $r$ periodic.

On a compact neighborhood of the limiting motion there is a change of variables
$$
 Z=Z_c+\varepsilon B_1(Z_c,\phi)+\varepsilon^2 B_2(Z_c,\phi)
                         +\varepsilon^3 B_3(Z_c,\phi)
$$
with smooth periodic coefficients of mean zero such that
$$
 (Z_c)_h=g_0(Z_c)+\varepsilon g_1(Z_c)+\varepsilon^2 g_2(Z_c)
                        +O(\varepsilon^3).                            \tag{1}
$$
Indeed at the three successive orders the expressions to separate into mean $g_j$ and oscillation $\partial_\phi B_{j+1}$ are
$$
 f_0,\qquad f_1+Df_0 B_1-DB_1 g_0,\qquad
 f_2+Df_1 B_1+Df_0 B_2+\tfrac12 D^2 f_0[B_1,B_1]-DB_1 g_1-DB_2 g_0 .
$$
All $D$ here act on the slow state. The change is invertible near this compact set for small $\varepsilon$ by proximity to the identity in first derivatives. All estimates are uniform with any fixed finite number of slow and phase derivatives, after shrinking the neighborhood. The coefficients respect angle translation by $2\pi$, so the change is single valued on the full state.

The following precision is useful even when $Q$ is not a multiple of $P$:
$$
              Z_c(\phi+kQ)=Z_c(\phi)+O(\varepsilon^3)
                   \quad (0\le k\le N).                              \tag{2}
$$
We write the states as functions of phase and compare angles modulo $2\pi$. Indeed the $N$ states with spacing $Q$ constitute a cyclic list, since $NQ=MP$. Ignoring the remainder in (1) gives the same autonomous time-$H$ map at every step, with a step error $O(\varepsilon^3)$ by the integral equation and Gronwall's inequality. This map tends in $C^1$ to the time-$p$ oscillator map, and the states in the list converge to one point. As in Section 1 of [ThreeShapes.md](ThreeShapes.md), the displacement derivative of that map squares to zero. Its estimate (1) proves (2) in a common chart. The estimate is uniform in the starting point by compactness. It also holds after one differentiation with respect to the starting phase, since $d/d\phi=\varepsilon d/dh$ in (1) and the autonomous fields are uniformly Lipschitz.

## 2. The equation for two sheets

Put $G=Uv$ and $J_3=U^3$. Direct phase integration gives
$$
 \begin{split}
  (B_1)_Y&=e(r-iU)/\sqrt w,\\
  (B_1)_w&=-xG/3-yJ_3/6,\qquad
  (B_1)_\psi=(-xJ_3/6+yG/3)/w,\\
  g_0&=(\gamma e/\sqrt w,-2x/3,-y/(3w)).
 \end{split}                                                         \tag{3}
$$
Here subscripts on $B_j$ denote components. We used $G'=1-3u^2$, $J_3'=6uv$ and $u^2+v^2=1$.

Suppose two distinct points have identical positions. By injectivity of one traversal of the limiting ellipse, their phase difference modulo $MP$ is $kQ+o(\varepsilon^{-1})$ for some $0\le k<N$. In fact it is $kQ+O(1)$. To see this, (2)–(3) show the corrected positions are within $O(\varepsilon)$ after removing $k$ turns. Over an $o(1)$ interval in the slow clock, their longitudinal speed in the initial direction $e_c$ is bounded below by a positive constant by (1),(3). Thus the slow interval is $O(\varepsilon)$. The same reasoning applies along any subsequence, giving a uniform bound for the phase error.

Write the first phase as $a$ and the second as $a+kQ+d$ with bounded $d$. Put
$$
       \Delta=kQ\bmod P,\qquad b=a+\Delta+d,\qquad
       H_0(s)=\gamma s+r(s)=\int_0^s u(t)\,dt .
$$
The last identity uses oddness of $r$. For $k\ne0$ we can take $0<\Delta<P$ and it belongs to a fixed finite set by coprimality. Take $\Delta=0$ for $k=0$.

Subtract first position from second, rotate by $e_c(a)^{-1}$ and multiply by $\sqrt{w_c(a)}/\varepsilon$. The resulting complex function is
$$
          H_0(b)-H_0(a)-\gamma\Delta
                     -i(U(b)-U(a))+O(\varepsilon).                    \tag{4}
$$
This is uniform in $C^1$ in the two local phase arguments $a,b$. Indeed over the bounded offset $d$ the corrected position advances by $\varepsilon d\,\gamma e_c/\sqrt{w_c}+O(\varepsilon^2)$ by (1)–(3). All errors have the same order under bounded phase derivatives by the integral equation, or directly by differentiating with (1). When $k=0$ the leading real equation forces $d=0$ since $H_0$ is strictly increasing. The actual curve is uniformly locally injective in the fast variable since its speed after division by $\varepsilon$ is bounded below and the derivative of its tangent in phase is bounded. Hence this case produces no crossing.

For $k\ne0$, equality of $U$ requires $b=a$ or $b=-a$ modulo $P$. The first is impossible in (4) at leading order. The second gives
$$
         b=lP-a,\qquad 2H_0(a)=\gamma(lP-\Delta)                       \tag{5}
$$
for an integer $l$, by oddness and the increment of $H_0$. There are exactly two possibilities per first phase period modulo simultaneous translation by $P$. At each, $v(a)\ne0$ because extrema would give $b=a\bmod P$. The Jacobian in (4) has absolute determinant $2u(a)|v(a)|$. This is positive except when $U(a)=0$, which occurs exactly for $\Delta=P/2$ by the quarter-period symmetries. At each regular solution there is exactly one nearby transverse crossing by $C^1$ convergence and invertibility. For instance apply contraction to the two equations after multiplication by the inverse limiting derivative and subtraction from the identity on a sufficiently small fixed ball. The remaining possible loss of transversality is treated next.

## 3. Opposite phases

Here $\Delta=P/2$ and the leading solutions are $a=a_0$ a zero of $U$, $b=b_0=a_0+P/2$, $d=0$. Since $r$ is odd and has period $P/2$, $r$ vanishes at both phases. Also $G=J_3=0$ there. Thus all of $B_1$ vanishes at these endpoints. The first nonzero longitudinal gap in (4) at the leading solution is
$$
   \varepsilon\,\sqrt{w_c}\,
   \operatorname{Re}\!\left(e_c^{-1}
        ((B_2)_Y(Z_c,b_0)-(B_2)_Y(Z_c,a_0))\right)+O(\varepsilon^2) .    \tag{6}
$$
Here the corrected state is evaluated at the first point. Equation (2) is what permits us to use precisely the same slow state at both points to this accuracy.

At fixed slow state, consider the longitudinal component in the second equation for the change of variables in Section 1. Suppressing the common factor $w^{-3/2}$, before removal of its mean it equals
$$
 D=-uW/2+vB-uUL/2-xr/3+yU/3,\quad
 W=-xG/3-yJ_3/6,\quad B=-xJ_3/6+yG/3 .
$$
Indeed variation of the first position velocity in (3) with respect to amplitude and angle gives the first two terms, the denominator gives the third, and subtracting the derivative of $(B_1)_Y$ in direction $g_0$ gives the last two. The part even under translation by $P/2$ integrates to zero on a half period after mean subtraction. The odd part is simply
$$
 \tfrac12(D(\phi)-D(\phi+P/2))=\tfrac23 y U v^2
             =\frac{y}{3}(\theta+uv)',                                \tag{7}
$$
where $\theta=\arg(u-iv)$ in $[-\pi/2,\pi/2]$. Indeed $\theta'=U$, $u'=Uv$, $v'=-Uu$. Between the two zeros the change of $\theta$ is $\pm\pi$, and $uv$ vanishes at both ends. Thus (6) equals
$$
              \varepsilon C_0+O(\varepsilon^2),\qquad
              C_0=\pm\frac{\pi y}{3w}.                                \tag{8}
$$
The magnitude of this coefficient is uniformly bounded away from zero, since the limiting oscillator is nondegenerate. [Lean verification of (7) and its integral](../../SolitonClassification/CrossingSplit.lean).

For precision about the roots, put $a=a_0-s$. The imaginary equation of (4) determines $b=b_0+s+O(\varepsilon)$ in $C^1$ on a fixed small neighborhood, since $|v(b_0)|=1$. The solution at $\varepsilon=0$ follows by reflection of the oscillator. At $s=0$ this replacement of $b_0$ changes (8) by $O(\varepsilon^2)$, since $H_0'(b_0)=0$ and the error in (4) is $O(\varepsilon)$ in $C^1$. Call the resulting real equation $D_*(s)=0$. Its derivative is $2u(a_0-s)+O(\varepsilon)$ uniformly. Therefore
$$
 \begin{aligned}
 D_*(s)&=s^3/3+\varepsilon C_0+
             O(|s|^4+\varepsilon |s|+\varepsilon^2),\\
 D_*'(s)&=s^2+O(|s|^3+\varepsilon).
 \end{aligned}
$$
Every nearby zero has $|s|=O(\varepsilon^{1/3})$, by absorbing the fourth-order term. On bounded sets in $q=s/\varepsilon^{1/3}$, the rescaled equation $D_*(\varepsilon^{1/3}q)/\varepsilon$ differs from $q^3/3+C_0$ by $o(1)$ in $C^1$. The latter has one simple real zero, uniformly separated from zero as $C_0$ ranges over a compact set avoiding zero. Hence the perturbed equation has exactly one nearby root, and it too is simple. More explicitly choose a fixed large $R$ containing the bounded rescaled zeros and a small $\delta>0$ with $\delta^3/3<\inf|C_0|$ and $R^3/3>\sup|C_0|$. For large indices the value error is smaller than both margins and the derivative error is at most $\delta^2$. The [Lean theorem on perturbed cubics](../../SolitonClassification/CubicCrossing.lean) gives uniqueness and a positive derivative under these bounds. This proves transversality, since the imaginary equation was solved with nonzero derivative in the other variable. In fact the absolute sine of the crossing angle for this exceptional separation is comparable to $\varepsilon^{2/3}$, from the two derivative estimates and the uniformly bounded, nonvanishing rescaled speeds.

## 4. No triple points and the total count

For a fixed first phase modulo $P$, equation (5) determines $\Delta$ uniquely modulo $P$. Different $k$ in $1,\ldots,N-1$ give distinct values of $\Delta$. For a given $k,a$ the leading second phase $b$ is also unique by strict increase of $H_0$. Thus a limiting triple point would have two other parameters within $o(1)$ in phase modulo $MP$ of one another. This contradicts the local injectivity already used above. This compactness argument is uniform since the set of phase separations is finite.

For each $k=1,\ldots,N-1$ there are two solutions per first phase period, with the local uniqueness just proved. To avoid an endpoint convention one may start the count at a phase different from all the finitely many leading solutions modulo $P$. The error estimates are uniform over the $M$ periods. No other solutions can occur, since any contrary sequence has bounded offsets and a subsequence converging modulo simultaneous phase translation to (5). We obtain $2M(N-1)$ ordered pairs. Each double point accounts for two orders, yielding the claimed count.

The [Lean proof](../CollisionCount/README.zh.md) of the crossing count and transversality uses half-wave returns, signed separation and secant estimates. It counts points in the original physical period without any symmetry hypothesis. The [uniform angle theorem](../NarrowCount/README.zh.md) proves the two-sided estimate for the exceptional angles and counts them. For even $N$ there are exactly $M$ such double points, while for odd $N$ all crossing sines are uniformly bounded away from zero.
