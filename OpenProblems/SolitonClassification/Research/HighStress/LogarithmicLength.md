# Quantized pitch and the sharp logarithmic length correction

The Lean proofs cover the [lower bound](../AttainmentCriterion/README.zh.md) and [attainment in (1)](../SharpLength/README.zh.md), [quantization in (2)](../PitchQuantization/README.zh.md), [winding and pitch in (3)](../WindingLaw/README.zh.md) and the [two-sided integral in (13)](../LogarithmicArc/README.zh.md). The [real angle correction (7), chord estimate (14) and uniform windows](../PrimitiveWindow/README.zh.md) are also verified. See the [proof index](../LengthExcess/README.zh.md) for the scope of each result.

Use the notation of [RotatingRadialWave.md](RotatingRadialWave.md). In particular $C_{\rm f}\le-1/100$ is the [transverse limit](FrozenSign.md) of the positive unstable frozen orbit. Put
$$
 D=\sqrt{3\gamma},\qquad \omega=\sqrt{\gamma/3},\qquad
 \Lambda_*=2D(1+1/\gamma),\qquad \delta=A^{-2/3},\qquad
 c_* =D^{1/3}C_{\rm f}.
$$
We consider smooth closed similarity profiles with $a>0$, $a^2+b^2=1$, $A^2=\max|S|\to\infty$. The period of length $L$ may be any closed period.

**Theorem.** The optimal next order in the minimum length is positive and logarithmic,
$$
 \liminf_{A\to\infty}\frac{L-\Lambda_* A}{A^{-1/3}\log A}
                         \ \ge\ \frac{2c_*^2}{3\omega}>0 .             \tag{1}
$$
The [rotating radial waves](RotatingRadialWave.md) attain this bound as a limit.

For every sequence with $L/A\to\Lambda_*$ one has
$$
 \operatorname{dist}\left(\frac{\pi b}{4\delta},
                             \{0,c_*,-c_*\}\right)\longrightarrow0 .    \tag{2}
$$
If in addition $L-\Lambda_* A=o(1)$, the only turning numbers $m$ possible for large indices are $-1,0,1$, and
$$
                   \left(\frac{\pi b}{4\delta}\right)^2
                          = c_*^2(1-m^2)+o(1).                        \tag{3}
$$
Thus the zero-turn case at this length requires genuine rotation. In particular (3) holds whenever the quotient in (1) is bounded above. In that assertion the physical length error tends to zero, a stronger hypothesis than convergence of the length ratio.

We first prove a local version of (2) valid for every limiting diameter traversal with a nonempty radial segment at each end pointing into the interior of its diameter. No rate of convergence is needed. The two signed offsets of the traversal determine both the pitch and the excess length.

## 1. A frozen orbit is forced at an outward radial departure

Consider a general sequence of arcs with scales $R\to\infty$, $a\to1$ and bounded $bR^{2/3}$. Write
$$
     \tau=(s-s_0)/R,\qquad Y=X/R,\qquad W=S/R^2.
$$
After rotations, suppose the locally uniform limits on $-c<\tau<2/\gamma$, $0<c<1$, are, for a unit vector $E$,
$$
 \begin{array}{ll}
 Y\to(1+\tau)E,\quad W\to0 &(-c<\tau\le0),\\[2mm]
 Y\to(1-\gamma\tau)E,\quad
 W\to-w_0(\tau)E &(0\le\tau<2/\gamma),\qquad
 w_0(\tau)=(2\tau-\gamma\tau^2)/3 .
 \end{array}                                                         \tag{4}
$$
We can shrink $c$ freely. Use the fast coordinate $x=R^{1/3}(s-s_0)$,
$$
 K=k/R^{1/3},\quad V=k_s/R^{2/3},\qquad
 W_f=S/R^{2/3},\quad A_f=|W_f|,\quad h=-W_f\cdot E .
$$
Here $x=R^{4/3}\tau$. The equations give
$$
 (W_f)_x=-(\mathcal D Y\cdot N)N,\qquad
 T_x=KN,\quad K_x=V,\quad V_x=-K^3/2-\mathcal D Y\cdot N .
$$
Whenever $|\mathcal D Y-E|\le\eta_0$ with $\eta_0$ small and $A_f\ge H_0$ with $H_0$ large, there is a corrected projection satisfying
$$
           |\widehat h-h|\le1,\qquad \widehat h_x\ge1/4 .              \tag{5}
$$
Indeed take $\widehat h=h-\chi/\sqrt{A_f}$ from Section 3 of [the frozen calculation](RotatingRadialWave.md), using the fixed vector $E$ in $\chi$. In its derivative the term $h_x$ changes from $(E\cdot N)^2$ by at most $\eta_0$. The amplitude, direction and phase derivatives differ from the frozen ones by $O(\eta_0)$, $O(\eta_0/A_f)$ and $O(\eta_0/A_f)$ respectively, by direct substitution of $\mathcal D Y$ for $E$ in their formulas. Thus the estimate follows from (10) there. Shrink $c$ so that (5) applies wherever the amplitude is large on a fixed neighborhood of $\tau=0$ containing $[-3c/4,c/2]$.

On compact subintervals of $(-3c/4,0)$, $W_f$ is uniformly bounded. To see this, take points in such a compact interval with $A_f=M\to\infty$. We have $M=o(R^{4/3})$ by (4), and $|(W_f)_x|\le2$. Thus $A_f\ge M/2$ for at least $M/4$ units to either side. By (5) one of the two ends has $h$ large positive or large negative, of magnitude at least $M/20$ for large $M$. In the first case continue forward, in the second backward. Since $A_f\ge|h|$, (5) persists and forces at least linear growth of $|h|$ up to a bounded additive error. At a fixed small positive distance in $\tau$ still inside the radial interval this contradicts $W\to0$.

In fact $W_f\to0$ and $T\to E$ uniformly on those compact subintervals. For any translated sequence of inner coordinates about such points the limit on the whole line has bounded stress, with $\mathcal D Y$ frozen at a nonzero multiple of $E$. The projection $h$ is bounded and nondecreasing, with derivative a strictly positive multiple of $(E\cdot N)^2$. Translations to either end have subsequences converging to complete solutions with constant projection, since bounded $W_f$ bounds $K,V$. Then $T=\pm E$ is constant, $K=V=0$ and $h=0$. The two limiting projection values are therefore both zero. This forces the original limiting orbit to be straight too. Consequently $W_f\to0$ and $T$ approaches the set $\{E,-E\}$ uniformly. Continuity and the displacement in (4) select $E$.

Starting at $\tau=-c/2$, mark the **first** point with $h=2H_0$. It exists by the positive-stress wave in (4), and its $\tau$ coordinate tends to zero. Throughout the interval up to this first point $A_f$ is uniformly bounded. Indeed each piece above $H_0$ begins with $h\ge-H_0$ and has $h\le 2H_0$, so (5) bounds its duration by $4(3H_0+2)$ in $x$. Now translate $x$ to the mark. On bounded positive intervals $|(W_f)_x|\le2$, so there is a limiting frozen orbit after taking a subsequence, bounded on the whole negative half-line, with $h(0)=2H_0$. By translation to the negative end, the same monotone argument shows $W_f\to0$ there and $T$ tends to either $E$ or $-E$.

The negative end has $T\to E$. In fact for any points between $\tau=-c/2$ and the mark at distances tending to infinity in $x$ from the mark, the limiting tangent must be parallel to $E$. If they remain a positive slow distance from the mark this was just proved on the radial interval. Otherwise the bounded past stress gives, after translation to them, a bounded frozen solution on the whole line, forcing straightness. A change from $E$ to $-E$ at such distances would require intermediate tangents perpendicular to $E$, which is impossible.

Thus this orbit is the positive unstable solution in Section 2 of [RotatingRadialWave.md](RotatingRadialWave.md) or its reflection, up to translation. Indeed sufficiently far to the left $g=E\cdot T$ is positive and $K,V,f=-E\cdot N$ are small. At such a cut their scalar mean $l$ cannot vanish, by the backward uniqueness for small bounded solutions with specified terminal $l$ proved there, since the identically zero triple would also fit. After reflecting if necessary the positive branch there gives the unique small past solution with this $l$. Denote the sign by $\sigma=+1$ for the positive branch and by $\sigma=-1$ for its reflection.

## 2. Matching at both ends of a traversal

Put $\delta_R=R^{-2/3}$, $B=b/\delta_R$, $w=|W|$, $e=W/w$ and $I=\sqrt w\,Y\cdot Je$. At any sequence of interior points with $\tau\to1/\gamma$, (4) and the conclusion of Section 1 give
$$
 \frac{I}{\delta_R}=\sigma C_{\rm f}+ B\,M_*+o(1),\qquad
                    M_*=\frac{\pi}{4D}.                               \tag{6}
$$
Here and below pass to subsequences as needed to fix the signs. To verify (6), measure the slow time from the mark, which changes it by $o(1)$. At a large fixed positive inner time $x_1$ after the mark, $w/\delta_R^2\to A_f(x_1)$ of the frozen solution, its direction tends to that of the frozen stress, and $I/\delta_R$ tends to the corresponding frozen transverse quantity $B_f/\sqrt{A_f}$. As $x_1\to\infty$ the latter quantity tends to $\sigma C_{\rm f}$, and the stress direction to $-E$. All steps in (14)–(15) and the small-stress estimate of [RotatingRadialWave.md](RotatingRadialWave.md) therefore apply with $|b|$ in the bounds. They use only these data and the equations. More explicitly the slow amplitude from $\tau_1=\delta_R^2 x_1$ to a fixed small time satisfies $w\ge c_1(w(\tau_1)+\tau-\tau_1)$, and on later compact intervals it is bounded below by (4). Integrating the corrected $I$ equation divided by $\delta_R$ has error bounded in limsup by $C/A_f(x_1)$. Its mean term is
$$
       B\int_{\tau_1}^{\tau}\frac{|Y|^2}{3\sqrt w}\,dt
                           =B M_*+o(1)
$$
at the chosen points for fixed $x_1$, by the integrable bound at the small-stress end. This proves (6) on sending $x_1$ to infinity.

We will also need the actual tangent angle change. Write
$$
   \alpha=\arg\!\left(\frac{k^2/2-i k_s}{|S|}\right)
                 \in[-\pi/2,\pi/2]
$$
at the chosen interior point, identifying the plane with the complex numbers. The real angle increment from the radial point $\tau=-c/2$ to this point is
$$
                              \sigma\pi+\alpha+o(1).                  \tag{7}
$$
Indeed whenever $S\ne0$ the tangent angle equals the stress angle plus $\alpha$ modulo $2\pi$. In the frozen solution $h>0$ at every finite time by monotonicity and the nonzero unstable branch. Thus $T$ cannot equal $E$, and the tangent angle relative to $E$ stays in $(0,2\pi)$ for the positive branch, in $(-2\pi,0)$ for the negative one. Its stress angle is in the half-circle about $\sigma\pi$ and tends to $\sigma\pi$. These lifts agree by the formula for $\alpha$. They are the actual limiting lifts from the radial piece. Indeed the proof at the end of Section 1 shows that before any sufficiently remote negative inner time the tangent stays uniformly close to $E$ in the successive limits of large $R$ and large negative time. On bounded inner intervals use continuous dependence of the lifts. From $x_1$ on there is no further full turn of the stress angle. The small-stress estimates keep $Y$ near $E$ and $e$ near $-E$ up to a fixed small positive slow time, and then (4) keeps $e$ near $-E$ through the midpoint. This proves (7).

Now suppose also that the reversed traversal has an initial radial interval as in (4), with $E$ replaced by $-E$. Reversal sends $T,k,S$ to their negatives, keeps $k_s$ and $b$ unchanged, reverses the sign of $I$ and keeps $\alpha$ unchanged. Let $\sigma_L,\sigma_R$ be the two departure signs for forward and reversed arclength. Applying (6) at the same marked midpoint from both ends gives
$$
   \frac{\pi B}{4D}= -\frac{\sigma_L+\sigma_R}{2} C_{\rm f}+o(1),
   \qquad
   \frac I{\delta_R}=\frac{\sigma_L-\sigma_R}{2} C_{\rm f}+o(1).         \tag{8}
$$
By (7) the signed angle change from the first radial point to the second in the original orientation is $(\sigma_L-\sigma_R)\pi+o(1)$.

For example, in the diameter decomposition of [DiameterChains.md](DiameterChains.md), take a traversal of radius $d>0$ in $X/A$ with adjacent nonempty radial pieces both extending toward the center. Then (4) holds with $R=dA$, and $bR^{2/3}$ is bounded by [SmallPitchLimits.md](SmallPitchLimits.md). Equation (8) applies. In particular, if $b A^{2/3}$ has a nonzero limit, all such traversals must have the same limiting radius $d$. No assumptions on the rest of the chain or its period enter this rule.

## 3. Near the minimum length

For closed curves with $L/A\to\Lambda_*$, [DiameterChains.md](DiameterChains.md) gives a single limiting traversal at the maximum radius $D$ in $X/A$, together with a straight return at speed one. Set $R=DA$ and use the orientation of (4), taking the midpoint of the traversal at a point of maximum stress. Such a maximum always lies at the limiting midpoint by the explicit stress formula there. Hence (8) applies. At the maximum take the stress direction to be $1$ and write
$$
                    X/(DA)=u+iv .
$$
This notation for $u,v$ from now on follows [ClosedPeriodRemainders.md](ClosedPeriodRemainders.md). We have $I=v/D$ there and $\delta_R=D^{-2/3}\delta$. Therefore
$$
 \frac v\delta=c_*\frac{\sigma_L-\sigma_R}{2}+o(1),\qquad
 \frac{\pi b}{4\delta}=-c_*\frac{\sigma_L+\sigma_R}{2}+o(1).             \tag{9}
$$
The subsequence argument gives (2), and also
$$
                  v^2+(\pi b/4)^2=(c_*^2+o(1))\delta^2 .               \tag{10}
$$

We keep the logarithmic contribution from the rotated comparison in [ClosedPeriodRemainders.md](ClosedPeriodRemainders.md). To specify the scales, write
$$
 \Pi=\frac{S}{A\sqrt{|S|}},\qquad r=|\Pi|,\qquad ds=\frac{A r}{\omega}\,dx
$$
where $x=0$ at the stress maximum. This $x$ is now the slow comparison coordinate. Put $p=\sqrt{a+ib}$ near one and
$$
             \Pi^d(x)=\cos(px)-p(u+iv)\sin(px).
$$
We have $|u|=O(\delta)$ by Section 1 of the cited comparison, and $|v|+|b|=O(\delta)$ by (9). Choose a fixed sufficiently large $K$ and take $q=\pi/2-K\delta$. We can choose $K$ larger than the bound for $|v|/\delta$. The comparison arc $[-q,q]$ fits inside one period. On it the estimates there give
$$
 r\ge\tfrac12\cos x,\qquad
 |\Pi-\Pi^d|\le C\delta^3/\cos^2 x,\qquad
 \int_{-q}^q\big|r-|\Pi^d|\big|\,dx\le C\delta^2 .                        \tag{11}
$$
Its endpoint displacement in physical units is at least $A(2D-C\delta^2)$. Here we use the truncated interval in that comparison, using $\cos x\ge\sin(K\delta)$.

Uniformly on the interval,
$$
          \Pi^d=\cos x-u\sin x-i(v+bx/2)\sin x+O(\delta^2)
$$
by $p=1+ib/2+O(\delta^2)$. We can enlarge $K$ to ensure $\cos x-u\sin x\ge\tfrac12\cos x$. Thus
$$
 \int_{-q}^q r\,dx
      =2+\int_{-q}^q \frac{(v+bx/2)^2\sin^2 x}{2\cos x}\,dx+O(\delta^2).
                                                                         \tag{12}
$$
For details, the integrated $O(\delta^2)$ change in the vector affects its norm by at most the same order. In $\sqrt{h^2+j^2}$ with $h=\cos x-u\sin x$ and $j=(v+bx/2)\sin x$ the remainder after $h+j^2/(2h)$ is bounded by $C\delta^4/\cos^3 x$. Replacing $h$ in the denominator by $\cos x$ costs at most $C\delta^3/\cos^2 x$. Each error integrates to $O(\delta^2)$. The odd part of $h$ cancels and $2\sin q=2+O(\delta^2)$.

On each half of the integral in (12) replace the numerator by its value at $x=\pm\pi/2$. Its derivative is $O(\delta^2)$, so the total replacement error is $O(\delta^2)$. Since $\int_0^q\sec x\,dx=\log(1/\delta)+O(1)$, this yields
$$
 \int_{-q}^q r\,dx
    = 2+\big(v^2+(\pi b/4)^2\big)\log(1/\delta)+O(\delta^2)
    = 2+(c_*^2+o(1))\delta^2\log(1/\delta).                             \tag{13}
$$
The complement of this arc has length at least the endpoint displacement. Thus (13) and $\log(1/\delta)=\tfrac23\log A$ prove (1) whenever $L/A\to\Lambda_*$. For the general liminf, any subsequence with quotient bounded above must have $L/A\to\Lambda_*$ by the leading lower bound. This proves (1) without any length hypothesis.

## 4. Attainment by the mixed profiles

For the solutions of [RotatingRadialWave.md](RotatingRadialWave.md) denote the construction scale there by $R_0$, so $R_0/A\to D$. Their slow limit gives $L/A\to\Lambda_*$. We show that the complementary piece in Section 3 has length $2DA+O(A^{-1/3})$.

In the radial part $0\le s\le R_0$, estimate (4) of the construction gives $r\le C\delta$, and likewise on its central reflection. At both ends of the comparison arc, $r$ has size between $K\delta/3$ and $C_K\delta$ by (11) and the comparison formula. Choose $K$ sufficiently large. Then the comparison arc stays entirely inside the oscillating part and its endpoints are on the two sides of the maximum. More precisely, its endpoints converge in slow time to the ends of the limiting traversal. Indeed $r\to\cos x$ uniformly on the comparison interval by (11), so each physical half-length divided by $A$ tends to $1/\omega$. On the oscillating side near either endpoint of the limiting traversal one has
$$
             |S|/R_0^2\ \ge\ c_1 (\tau-\tau_1)
$$
for $\tau\ge\tau_1$ small, by the small-stress estimate of the construction. Here $\tau$ is distance in arclength from the constructed departure into the oscillating part divided by $R_0$, and $\tau_1=O(R_0^{-4/3})$. The same bound holds from the opposite end by central symmetry. Since $r=O_K(\delta)$ at the comparison endpoints, their physical distances to the radial part are $O(A^{-1/3})$.

On the constructed radial arc let $\theta$ be the tangent angle, and keep $\sigma(t),D_0=t(R_0)$ in the notation of (3)–(4) of that construction. With $\theta_0=\theta(t=D_0/2)$, integrating the weight in (4) there gives
$$
 |\theta(s)-\theta_0|
 \le C\left(
   b\left[1+\log\frac{1+R_0}{1+s}\right]
          +e^{-\mu(D_0-t(s))}+e^{-\mu D_0/2}\right).
$$
Indeed $\sigma(t)\,dt=ds/(1+s)$, and $s(D_0/2)$ is comparable to $R_0$. The integral of the square of the logarithmic bracket is $O(R_0)$ by substitution. The squared exponential term integrates to $O(R_0^{-1/3})$ by $ds/dt=1/\rho$ on the final half and exponential decay on the other half. Thus
$$
                 \int_0^{R_0}|\theta-\theta_0|^2\,ds=O(A^{-1/3})
$$
since $b=O(R_0^{-2/3})$. By central symmetry the tangent on the other radial half is the even extension. Consequently the complementary piece loses only $O(A^{-1/3})$ in projection onto the fixed direction of $\theta_0$, including its two extra end intervals. Its chord length is at most twice the maximum radius, hence at most $2DA+O(A^{-1/3})$ by [UniformRadius.md](UniformRadius.md). This proves the claimed complementary length using the lower displacement bound as well. Equation (13) now gives equality in the limit in (1).

## 5. Winding when the physical excess tends to zero

Suppose $L-\Lambda_* A=o(1)$. On the complementary piece of the comparison arc, let $E_i$ be the unit chord direction in forward orientation, using $i$ for the sequence index. The length and displacement estimates imply
$$
                 \int_{\rm complement}|T-E_i|^2\,ds=o(1)              \tag{14}
$$
because the integral equals twice the length minus twice the chord length. The direction $E_i$ tends to the radial direction $E$ in (4).

We claim that $T\to E$ uniformly on the portion of the return between the two fixed interior radial points used in (7), including near the center. This portion stays a positive slow distance from either end of the complementary piece, since the endpoints of the comparison arc converge in slow time to the traversal endpoints as in Section 4. Suppose there are offending points $s_i$. Pass to a subsequence.

If $|X(s_i)|$ stays bounded, consider a fixed unit neighborhood of each point. The position is bounded, so $S_s$ is bounded. If $|S(s_i)|\to\infty$, the same holds uniformly there. On this interval, where $e=S/|S|$, the oscillator coordinates give $T=ue-vJe$ with $u=U^2/2$, $v=U'$, and
$$
   \phi_s=\sqrt{|S|}+O(1/|S|),\qquad |e_s|=O(1/|S|).
$$
Thus $\int T\,ds=\gamma\int e\,ds+o(1)$ by the bounded periodic primitives of $u-\gamma,v$, contradicting (14) since $\gamma<1$. With bounded stress the tangent is uniformly Lipschitz and (14) itself gives convergence at the points.

If $R_i=|X(s_i)|\to\infty$, use $\tau=(s-s_i)/R_i$ on a fixed small interval about zero inside the complementary piece. This is possible since $R_i=O(A)$ and $s_i$ stays a positive slow distance from its ends. There $Y=X/R_i$ tends to $Y_*+\tau E$ on a subsequence, $|Y_*|=1$, by (14). We claim that $W=S/R_i^2\to0$ locally uniformly there. Its derivative in $\tau$ is bounded. If the claim fails, on a further fixed interval $|W|$ is bounded below by a positive constant, possibly tending to infinity. In either case $\dot\phi=R_i^2\sqrt{|W|}+O(1/|W|)$ and $\dot e=O(1/|W|)$ by (12) of [RotatingRadialWave.md](RotatingRadialWave.md). Integrating bounded phase primitives divided by $R_i^2\sqrt{|W|}$ again gives $\int T\,d\tau=\gamma\int e\,d\tau+o(1)$, contradicting (14).

Shrink the interval so that $\mathcal D Y$ is close to $Y_*$. The boundedness argument using (5) now applies with $Y_*$ as fixed unit vector, since $W\to0$. It uses only this smallness and closeness to the fixed vector. It gives locally bounded $W_f=S/R_i^{2/3}$. At every interior point sequence the translated frozen limit is therefore bounded on the line with nonzero frozen position. The monotone projection argument forces its tangent to be parallel to that position. Thus $|\det(T,Y)|\to0$ uniformly on compact subintervals. Since $T\to E$ in local $L^2$ by (14), this implies $\det(E,Y_*)=0$. Now $Y_*+\tau E$ stays parallel to $E$ and nonzero. Continuity selects one sign of the tangent throughout a smaller interval and (14) selects the positive one. This contradicts the offending points and proves the uniform assertion.

The tangent increment over this whole part of the return is therefore $o(1)$ as a real angle. The other part has increment $(\sigma_L-\sigma_R)\pi+o(1)$ by (7) applied from both ends. Consequently the integer turning number satisfies $m=(\sigma_L-\sigma_R)/2$ on the subsequence for all sufficiently large indices. Together with (9) this gives (3) and the turning number restriction by subsequence extraction.
