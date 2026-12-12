# Global structure of degenerate similarity limits

Use the notation of [the radius estimate](UniformRadius.md). Write $T=X_s$, $N=iT$ and
$$
 F=k_{ss}+k^3/2=-(a+ib)X\cdot N,\qquad S=(k^2/2)T+k_s N,
 \qquad A^2=\max|S|,\quad a^2+b^2=1,\quad a>0.
$$
The dilation center is zero. A support period repeats $k,k_s,X\cdot T,X\cdot N$. A closed period also repeats the position and frame. Denote the bending energy by $E=\tfrac12\int k^2\,ds$, and let $N_0$ count the sign-changing zeros of $k$ in a half-open interval. Define
$$
 \tau=s/A,\qquad \epsilon=A^{-2},\qquad
 Y=X/A,\qquad W=S/A^2,\qquad w=|W|,
$$
and use
$$
 D=\sqrt{3\gamma},\qquad \omega=\sqrt{\gamma/3},\qquad
 \kappa_*=\frac{\pi}{P\omega}=\sqrt{\frac{3\pi}{8}}.
$$
Here $P$ is the period of $U''=-U^3/2$, $U(0)=\sqrt2$, $U'(0)=0$ and $\gamma$ is the average of $U^2/2$ over that period. The last equality uses $P^2\gamma=8\pi$, evaluated in [ShortPeriodClassification.md](ShortPeriodClassification.md).

**Conclusions.** In every nonelliptic limit, the positions and stresses lie on one fixed line on each connected component of the complement of $\{Y=W=0\}$. On it the path consists of diameter traversals of speed $\gamma$ joined by radial segments of speed one. The joining rule, possible accumulation and exact period formulas are given below. A change of line can occur only at a simultaneous zero. The theorem describes all limits necessarily obtained from the equation. It does not claim realization of every possible concatenation.

For **all** closed periods of high-stress profiles, with no bounds on winding, multiplicity or period, the following constants are sharp:
$$
 \liminf_{A\to\infty}\frac L A\ \ge\ 2D(1+1/\gamma),\qquad
 \liminf_{A\to\infty}\frac{E}{A^3}\ \ge\ \frac{4D}{3},\qquad
 \liminf_{A\to\infty}\frac{EL}{A^4}\ \ge\ 8(1+\gamma).                    \tag{1}
$$
Here $L$ is the physical length of the chosen closed period. Equality in the length bound along a sequence forces the limiting path to traverse the largest diameter once at speed $\gamma$ and once at speed one. The same holds for equality in the product bound. The [radial-wave expanders](RadialWave.md) attain all three bounds along one sequence.

## 1. Counting across stress zeros

We first record estimates valid before passing to a limit. For every finite interval $I$ in $\tau$ on the lifted profile let $N_I,E_I,V_I$ be its inflection count, physical bending energy and physical total absolute curvature $\int |k|\,ds$. Then for large $A$,
$$
 \begin{aligned}
 \left|\epsilon N_I-\frac2P\int_I\sqrt w\,d\tau\right|
     &\le C(\epsilon+\epsilon^{1/3}|I|),\\
 \left|\epsilon V_I-\frac{2\pi}{P}\int_I\sqrt w\,d\tau\right|
     &\le C(\epsilon+\epsilon^{1/3}|I|),\\
 \left|\frac{E_I}{A^3}-\gamma\int_I w\,d\tau\right|
     &\le C(\epsilon+\epsilon^{2/3}|I|).                               \tag{2}
 \end{aligned}
$$
Here $C$ is independent of the interval and period. The first estimate holds also if all distinct zeros are counted, including those without a sign change.

Indeed $|Y|$ is uniformly bounded by [SmallPitchLimits.md](SmallPitchLimits.md), hence $w$ is uniformly Lipschitz by $W_\tau=-((a+ib)Y\cdot N)N$. Put $\eta=K\epsilon^{2/3}$ with fixed sufficiently large $K$. Decompose $I$ into high pieces $w\ge\eta$ and low pieces $w\le2\eta$ by switching from high to low at $\eta$ and from low to high at $2\eta$. Start in either applicable type. Lipschitz continuity bounds the number of pieces by $C(1+|I|/\eta)$, since successive switches are separated by at least a fixed multiple of $\eta$.

On each high piece there is a lifted phase $\phi$ with
$$
       k/A=\sqrt w\,U(\phi),\qquad k_s/A^2=wU'(\phi),\qquad
       \phi_\tau=\sqrt w/\epsilon+O(1/w).
$$
This follows by differentiation as in [the phase equations](ExponentialPitch.md), using bounded $|Y|$. Thus $\phi$ is increasing. The inflection count equals $2\Delta\phi/P+O(1)$, since each phase period contains exactly two simple zeros. Also
$$
       \int_0^P |U|\,d\phi=2\pi .
$$
In fact the angle of $U^2/2-iU'$ in $[-\pi/2,\pi/2]$ has derivative $U$ and moves between the two extreme angles twice in one period. Replacing $\sqrt w\,d\tau$ by $\epsilon\,d\phi$ when integrating either $1$ or $|U|$ costs at most $C\epsilon/\eta$ times the length of the piece. Since $\epsilon V_I$ integrates $\sqrt w\,|U|$ on the high pieces, the first two errors there sum to the bounds in (2).

For the third estimate let $q$ be a bounded periodic phase primitive of $U^2/2-\gamma$. Then
$$
 \frac{d}{d\tau}(\epsilon\sqrt w\,q(\phi))
            =w(U^2/2-\gamma)+O(\epsilon/\sqrt w).
$$
The normalized bending integrates $wU^2/2$ here. The error integrals sum to at most $C\epsilon |I|/\sqrt\eta$. There are only two outer endpoints with possible error $O(\epsilon)$. Each switch contributes at most $C\epsilon\sqrt\eta$. This proves the desired energy estimate on the high pieces.

On a low piece $|k|\le C A^{1/3}$, so the two curvature integrals contribute at most the indicated errors, as do their comparison integrals. To count the zeros use
$$
 k_{sss}=Gk-\tfrac32 k^2k_s-b,\qquad G=(a+ib)X\cdot T,\quad |G|\le C A.
$$
In the variable $x=A^{1/3}s$, $f=k/A^{1/3}$ satisfies
$$
                f'''=(G/A)f-\tfrac32 f^2 f'-b A^{-4/3}.
$$
Both coefficients of $f,f'$ are bounded on the piece. On a sufficiently short fixed interval in $x$ there are at most three distinct zeros. Otherwise $f,f',f'',f'''$ each vanish somewhere there by Rolle's theorem. At a zero of $f'''$ bound the constant term by $C(\|f\|_\infty+\|f'\|_\infty)$, so $\|f'''\|_\infty$ has the same bound with an enlarged constant. The three lower norms are bounded successively by the interval length times the next norm. For a small enough length this forces $f=0$ throughout, impossible by uniqueness of the support equations and periodicity. Thus low pieces contribute at most $C(1+|I|/\eta+A^{4/3}|I|)$ zeros in total. Multiplication by $\epsilon$ proves (2), also absorbing the convention for zeros at the switching points.

In particular on locally uniformly converging sequences the measures of normalized inflection count, absolute curvature and bending converge locally to the three densities in (2), using the limiting $w$. This remains true on intervals meeting the simultaneous zero set.

## 2. Structure on the whole line

Take any sequence $A\to\infty$ and place a stress maximum at $\tau=0$. Pass to a locally uniform limit of $(Y,W)$ on the line and now use the same letters for the limiting fields. Such limits exist by the position bound and uniform Lipschitz estimates. The [averaging and local scale selection](SmallPitchLimits.md) give two inputs.

* On each component where $w>0$, let $\Pi=W/\sqrt w$ and $d\tau/d\sigma=\sqrt w$. Then $Y_\sigma=\gamma\Pi$ and $\Pi_\sigma=-Y/3$. A nondegenerate ellipse occupies the entire line. Otherwise the component is a straight harmonic oscillation between consecutive zeros of $\Pi$.
* On any open interval with $W=0$ and $Y\ne0$, the motion is radial at speed one with a fixed sign.

We assume first that we are in the nonelliptic case. Define
$$
 H(\tau)=\sqrt{|Y(\tau)|^2+D^2 w(\tau)},\qquad
 \mathcal C=\{\tau:H(\tau)=0\}.
$$
On every component $J_j$ of $w>0$ the scalar $H$ is conserved by the oscillator equations. Write $d_j>0$ for its value, $r_j=d_j/D$ and $\tau_j$ for the midpoint. Then $0<r_j\le1$, and for a unit vector $e_j$,
$$
 \begin{aligned}
 J_j&=(\tau_j-r_j/\omega,\ \tau_j+r_j/\omega),\\
 Y(\tau)&=\gamma(\tau-\tau_j)e_j,\\
 W(\tau)&=\big(r_j^2-\omega^2(\tau-\tau_j)^2\big)e_j .
 \end{aligned}                                                        \tag{3}
$$
Indeed $\Pi$ is collinear on that component and has fixed direction $e_j$ in its interior, so $Y_\tau=\gamma e_j$. The endpoints have $W=0$, $Y=\pm d_j e_j$. The conserved value gives the displayed formula and $\max_{J_j}w=r_j^2$. In particular the interval through zero has $r_j=1$ and midpoint zero.

On any compact subinterval of $\mathbb R\setminus\mathcal C$ only finitely many such traversals can meet the interval. Where $H$ has a positive lower bound, (3) gives a positive lower bound for their lengths, and their lengths are also bounded above. Outside these traversals and their endpoints, $W=0$ locally. Hence the second input applies, giving a radial line segment of speed one. The direction is constant since differentiation of $Y/|Y|$ gives zero. A component of $\mathbb R\setminus\mathcal C$ cannot consist solely of such a radial segment. Its radius would be affine of slope $1$ or $-1$, positive, bounded, and zero at every finite endpoint.

Each meeting of two successive segments in $\mathbb R\setminus\mathcal C$ occurs at a nonzero point, so both segments belong to the **same line through the origin**. Local finiteness propagates this throughout each component. The following rules are therefore necessary.

1. A traversal of radius $d_j$ starts at radius $d_j$ on one side and ends at radius $d_j$ on the opposite side. The next traversal in the same component begins on that latter side and goes in the opposite direction. Thus $e_{j+1}=-e_j$ for consecutive traversals.
2. The connecting zero-stress segment has length $|d_{j+1}-d_j|$ in $\tau$, with no waiting. If the radii coincide the two traversals meet directly. An initial or final radial segment next to $\mathcal C$ has length equal to the adjacent radius.
3. Finite accumulation of traversals is possible only in $\mathcal C$. Their radii must tend to zero there. On every bounded interval the sums of the radii of traversals meeting it are finite by (3). In particular at most $2+L\gamma/(2d)$ traversals of radius at least $d>0$ meet an interval of length $L$.
4. At $\mathcal C$ both fields are zero and their derivatives are zero almost everywhere on that set, by Lipschitz continuity. The function $H$ is globally $1$-Lipschitz. Indeed it is locally piecewise affine with slopes $0,\pm1$ off $\mathcal C$, continuous and zero on $\mathcal C$. For points in distinct complementary components use the intervening zero and nonnegativity. In particular the variation of $H$ on any interval equals the total duration of the radial segments there.

These rules account for every parameter on the line, allowing countably many intervals and an arbitrary closed residual set only at zero position and zero stress. We have not established which residual sets can occur, or which sequences of radii can be joined by the original equation.

## 3. Exact formulas for finite limiting periods

Suppose that the chosen support periods have lengths $L$ with $L/A\to l<\infty$. We have $l>0$ in the nonelliptic case since $w$ has a nonconstant limit. In fact if the periods tend to zero the scalar $w$ tends uniformly to one by its uniform Lipschitz bound and normalization. After taking a subsequence the frame rotations converge modulo $2\pi$, so the two vector fields repeat after $l$ up to that rotation, and $H,w$ are $l$-periodic.

Count all traversals by their midpoints modulo $l$, including each radius $r_j$ with its multiplicity. Let $|\mathcal C|$ denote the measure of $\mathcal C$ on one period and $\operatorname{Var}(H)$ the variation over that period. Then
$$
 \begin{aligned}
 l&=|\mathcal C|+\frac{2}{\omega}\sum_j r_j+\operatorname{Var}(H),\\
 \lim\frac{N_0}{A^2}&=\kappa_*\sum_j r_j^2,\qquad
 \lim\frac{E}{A^3}=\frac{4D}{3}\sum_j r_j^3 .                           \tag{4}
 \end{aligned}
$$
The length formula follows from the preceding decomposition. For the others use (2), uniform convergence on bounded intervals and
$$
    \int_{J_j}\sqrt w\,d\tau=\frac{\pi r_j^2}{2\omega},
      \qquad \int_{J_j}w\,d\tau=\frac{4r_j^3}{3\omega}.
$$
All sums converge by the length formula. The residual set may contribute to duration, but its normalized inflection count and bending masses vanish.

If $\mathcal C$ is empty, there are finitely many traversals in the period. In that case
$$
             \operatorname{Var}(H)=D\sum_{\rm cyclic}|r_{j+1}-r_j|,
$$
and the limiting rotation modulo $2\pi$ is zero for an even number of traversals and $\pi$ for an odd number, since their directions alternate on the same line. In particular every **closed** period has an even count in this case. With $\mathcal C$ nonempty the analogous variation sum is taken within each complementary component, adjoining radius zero at its ends, also when the end is an accumulation of radii tending to zero.

For comparison, if the limiting oscillator is nondegenerate and the periods are closed, a finite positive limiting period covers an integer number $q$ of full revolutions. This follows by periodicity of the limiting position, whose least period is the time for one circuit. The positive lower bound for closed periods also follows from [ShortPeriodClassification.md](ShortPeriodClassification.md). For an axis ratio $t\in(0,1]$ the formulas in this case are
$$
 \begin{aligned}
 f(\sigma)&=\cos^2(\omega\sigma)+t^2\sin^2(\omega\sigma),\\
 l&=q\int_0^{2\pi/\omega} f^{1/2}\,d\sigma,\qquad
 \lim\frac{N_0}{A^2}=2q(1+t^2)\kappa_*,\\
 \lim\frac{E}{A^3}&=q\gamma\int_0^{2\pi/\omega} f^{3/2}\,d\sigma .
 \end{aligned}
$$
Indeed $w=f$ by the oscillator solution based at a maximum, and $d\tau=\sqrt w\,d\sigma$.

## 4. Sharp bounds and the equality case

Now use closed periods. In a bounded sequence of scaled lengths with nonelliptic limit, take the traversal through a maximum of stress. By (3) it covers a diameter of length $2D$ at speed $\gamma$. The remaining part of the limiting path must join its two endpoints at speed at most one. This gives $l\ge 2D/\gamma+2D$. More explicitly, letting the index $0$ denote the chosen traversal,
$$
         l-2D/\gamma-2D
          \ \ge\ |\mathcal C|+
                       (1-\gamma)\frac2\omega\sum_{j\ne0}r_j .         \tag{5}
$$
Indeed the integral of the speed on the remaining part is at least the displacement $2D$. The speed is zero almost everywhere on $\mathcal C$ and is $\gamma$ on the other traversals. The energy lower bound follows already from the first traversal in (4).

If $l=2D/\gamma+2D$, the remaining part is the straight segment joining the endpoints at speed one almost everywhere. This follows by integrating the nonnegative difference between one and the projection of the velocity on the unit direction of the required displacement. In particular $W$ vanishes on the remaining part by (5), since $\gamma<1$. Conversely that limit gives equality in both the length and energy bounds. The [radial-wave construction](RadialWave.md) has exactly this limiting path in the present normalization.

In the elliptic case use $f\ge\cos^2(\omega\sigma)$ to obtain $l\ge4/\omega$ and $\lim E/A^3\ge8D/3$. Both exceed the corresponding bounds in (1). If $L/A\to\infty$ the length bound is automatic, while the energy estimate follows by integrating on a compact interval inside the maximal traversal, or on a full limiting ellipse, and using (2). Such an interval fits in one period for large indices, and in the diameter case we exhaust its interior. These subsequence arguments give (1) in general, since $D^2=3\gamma$. Equality in the product implies equality in both individual bounds, which proves the stated rigidity of the limit.

All assertions concern analytic limits and estimates of the original curves. No finiteness or nonaccumulation is assumed at the simultaneous zero set, and convergence of the original tangent fields on the oscillating portions is not needed.
