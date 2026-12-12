# A selected eccentricity and closed profiles with elliptic limits

We work with the unit generator normalization $a^2+b^2=1$, $a>0$, and the support and period conventions of [ShortPeriodClassification.md](ShortPeriodClassification.md). Write
$$
 S=(k^2/2)T+k'N,\qquad A^2=\max |S|,\qquad w=|S|/A^2 .
$$
We will need the lower bound $\min w\ge\delta>0$ for a sequence, not merely the absence of stress zeros separately for each member.

For the oscillator $U''=-U^3/2$, $U(0)=\sqrt2$, $U'(0)=0$, write $P$ for its period, $u=U^2/2$, $v=U'$, and use an overline for phase average. Define
$$
 \gamma=\overline u,\qquad c=3\gamma,\qquad \omega=\sqrt{\gamma/3},
 \qquad r'=u-\gamma,\qquad \overline r=0,\qquad h=\overline{r^2},
$$
where $r$ is periodic. The polynomial
$$
 \mathscr Q(d)=-\frac23 h-\frac{14}3\gamma^3+
                   \left(\frac{23}{36}-\frac74\gamma^2\right)d              \tag{1}
$$
has a unique positive root. Indeed $\gamma^2\le\overline{u^2}=1/3$, so the slope is at least $1/18$. Let $t_*\in(0,1)$ be the unique solution of
$$
              \mathscr Q\!\left(\frac{c(1-t_*^2)^2}{4t_*^2}\right)=0 .      \tag{2}
$$
All statements below use this exact definition. The numerical value $t_*\approx0.38035$ is included for orientation. The [Lean calculation](../../SolitonClassification/AxisRatio.lean) proves existence and uniqueness of the root from the moment bounds, along with the final coefficient combination. The derivation of those coefficients and existence of the profiles use the analytical argument below.

**Existence.** For every sufficiently large positive integer $j$ there is an embedded closed pure expander of turning number one with $4j$ simple inflections. Its least support period has tangent rotation $\pi$, and its first closed period consists of two least support periods. Its stress satisfies $A\to\infty$, $\min w\to t_*^2$. Up to rotation of the plane and a choice of starting point, the rescaled position $X/A$ tends to a centered ellipse with semiaxes $\sqrt c$ and $\sqrt c\,t_*$. In particular these profiles are distinct from the two short-period families, whose limits are circles.

**Selection.** Fix $\delta>0$ and a bound for $|\alpha|$. Consider any sequence with $A\to\infty$, $\min w\ge\delta$, and support periods with rotations $\alpha\in\pi\mathbb Z$ within the bound. This includes closed periods of bounded turning number. Outside the two short-period families, $\min w\to t_*^2$, and the only limiting ellipse up to rotation is the one above. More precisely, if $|\alpha|=n\pi$ is fixed, there are $n$ half revolutions of the limiting ellipse in the chosen support period. These conclusions also hold for mixed rotating and dilating supports under the stated assumptions.

The argument uses the second order change in a complex quantity recording the axes of the limiting ellipse. A first correction has zero mean drift. The second gives (1). The existence assertion uses two exact reflections, so it does not require a general theorem on persistence of invariant sets. The selection assertion does not prove uniqueness among all profiles close to the selected ellipse.

## 1. Variables and the averaged motion

Identify the plane with $\mathbb C$, with multiplication by $i$ for positive quarter rotation. For the construction we allow a free large scale $R$ in place of $A$ and use
$$
 \varepsilon=R^{-2},\qquad \tau=s/R,\qquad Y=X/R,\qquad
 w=|S|/R^2,\qquad e=S/|S|=e^{i\psi},\qquad \Pi=\sqrt w\,e .
$$
The new variables are
$$
 z=x+iy=Y/\Pi,\qquad d\tau/d\sigma=\sqrt w,\qquad
 k/R=\sqrt w\,U(\phi),\qquad k'/R^2=w v(\phi).
$$
Unless otherwise indicated the exact equations below are for $a=1$, $b=0$. For $b$ small the right sides, apart from the leading fast phase $w/\varepsilon$, change by $O(|b|)$ in all fixed orders of derivatives on compact sets with $w>0$. This follows directly from the [phase equations](ExponentialPitch.md), in which the only change in these variables is to replace $L=xv+yu$ by $(ax-by)v+(bx+ay)u$.

Use a subscript $\sigma$ for derivatives in the new time and a prime on functions of $\phi$ for phase derivatives. Set
$$
 \begin{aligned}
 L&=xv+yu,\qquad \lambda=-vL,\qquad \mu=-uL,\\
 X_1&=u-yuL+xvL/2,\qquad X_2=-v+xuL+yvL/2 .
 \end{aligned}
$$
The equations are
$$
 x_\sigma=X_1,\quad y_\sigma=X_2,\quad w_\sigma=\lambda w,\quad
 \psi_\sigma=\mu,\quad \phi_\sigma=w/\varepsilon+UL/2 .                  \tag{3}
$$
In particular $\phi$ is increasing when $\varepsilon$ is small and the other variables are confined to a fixed compact set with $w>0$. Since
$\overline v=\overline{uv}=0$, $\overline{u^2}=1/3$, $\overline{v^2}=2/3$, the average equations in $\sigma$ give
$$
                  Y_\sigma=\gamma\Pi,\qquad \Pi_\sigma=-Y/3 .            \tag{4}
$$
Their conserved quantities include the real size and the complex quantity
$$
                  E=|\Pi|^2+|Y|^2/c,\qquad
                  \mathcal E=c\Pi^2+Y^2 .
$$
The latter uses complex squares, not squared norms.

We record the finite interval averaging argument also for parameter derivatives, since we will use it at a circular limit. Prescribe a phase length $N$ and set $\phi=\phi_0+Nq$, $0\le q\le1$, $H=\varepsilon N$. In (3) the four slow right sides are multiplied by
$$
        \frac{d\sigma}{dq}=\frac{H}{w+\varepsilon UL/2}.
$$
For bounded $H$ and $N\to\infty$ with $b\to0$, the limiting motion is (4) with $d\sigma/dq=H/w$. Here the averaged solution is taken with the same initial slow data and the same $H$, on compact neighborhoods where it stays bounded and $w$ stays positive. Convergence is uniform, also in first derivatives with respect to the initial slow data and $H$ when $\varepsilon=H/N$ and $b$ is held fixed. One may append integrals of smooth periodic observables to this statement.

Indeed the slow field differs from its leading periodic field by $O(1/N+|b|)$ in two derivatives on such sets. The oscillatory part of the leading field has a bounded periodic phase primitive with bounded slow derivatives. Integration along a path of bounded first derivative gives an integral $O(1/N)$ by the chain rule. The integral equation and Gronwall's inequality give the claimed convergence up to the first exit from a slightly enlarged compact neighborhood, and the bound prevents exit for large $N$.

Explicitly, denote the slow variables by $Z=(x,y,w,\psi)$, the four right sides of (3) by $F_b$ with the indicated replacement in $L$, and set
$$
 B_N(Z,H,\phi)=\frac{H F_b(Z,\phi)}{w+(H/N)UL/2},\qquad
 B_\infty(Z,H,\phi)=H F_0(Z,\phi)/w .
$$
Here $F_0$ denotes the field at zero rotation. For a variation of the initial data $Z(0)$ in direction $D_0$ and of $H$ in direction $\eta$ the sensitivity satisfies
$$
 D_q=(\partial_Z B_N)D+(\partial_H B_N)\eta,\qquad D(0)=D_0,
 \qquad
 \partial_H B_N=\frac{w F_b}{(w+(H/N)UL/2)^2}.
$$
The phase argument $\phi_0+Nq$ is independent of these parameters. The variational equations have bounded solutions by the same inequality. Applying the preceding argument to the enlarged system gives convergence to the sensitivity equation of $\overline{B_\infty}$, since the partial derivatives commute with phase integration. For an appended integral just include its integrand in the vector $F_b$ and use zero initial data for the integral and its sensitivity. In Section 5, with $\eta=0$, an integrand tending uniformly to zero with its first $Z$ derivatives contributes a vanishing error in both equations.

## 2. Two periodic corrections

For a periodic function $f(x,y,\phi)$ put
$$
 \mathcal D_m f
  =X_1 f_x+X_2 f_y+(m\lambda+2i\mu)f+(UL/2)f_\phi .
$$
Thus $(w^m e^{2i\psi} f)_\sigma$ equals $w^m e^{2i\psi}(\mathcal D_m f+(w/\varepsilon)f_\phi)$. Let $f_0=c+z^2$, so $\mathcal E=w e^{2i\psi}f_0$. The leading derivative is
$$
            \mathcal D_1 f_0=c(-v-2iu)L+2z(u-iv).
$$
Write $G=Uv$ and $J_3=U^3$. Since $G'=1-3u^2$ and $J_3'=6uv$, the function
$$
 f_1=-2zr+2izU+
      c\big[(G/3+iJ_3/3)x+(J_3/6-2iG/3)y\big]
$$
has zero mean and $f_{1,\phi}=-\mathcal D_1 f_0$. The transformation $\phi\mapsto P/2-\phi$ negates $U,r$ and keeps $u,v$. Consequently $f_1$ and $\mathcal D_0 f_1$ are odd under this transformation. There is a unique zero-mean periodic $f_2$ with
$$
                    f_{2,\phi}=-\mathcal D_0 f_1 .
$$
We obtain the exact equality
$$
 \mathcal C=e^{2i\psi}\left(w f_0+\varepsilon f_1+
                        \frac{\varepsilon^2}{w}f_2\right),\qquad
 \mathcal C_\sigma=\frac{\varepsilon^2}{w}e^{2i\psi}\mathcal D_{-1}f_2.       \tag{5}
$$
For $b\ne0$ there is an additive error $O(|b|)$ on the right in all fixed slow derivatives on the indicated compact sets. Also
$$
 f_j(-x,y,-\phi)=\overline{f_j(x,y,\phi)}\qquad(j=0,1,2),                 \tag{6}
$$
where the overline in (6) denotes complex conjugation. This follows from the formula for $f_1$ and uniqueness of the zero-mean primitive for $f_2$, using that $\mathcal D_0 f_1$ takes the negative conjugate under this transformation. At $x=0$ and $\phi\in(P/2)\mathbb Z$ all three coefficients are therefore real.

## 3. Calculation of the second mean

The mean $\mathcal S=\overline{\mathcal D_{-1}f_2}$ is the cubic
$$
 \mathcal S=x(A_1+A_2 x^2+A_3y^2)+iy(B_1+B_2 x^2+B_3 y^2),
$$
where
$$
 \begin{array}{c|cc}
 j&A_j&B_j\\ \hline
 1&-4h/3-2\gamma+58\gamma^3/15&-\gamma/3-3\gamma^3\\
 2&1/3+9\gamma^2/5&2/9-12\gamma^2/5\\
 3&5/18+9\gamma^2/10&1/6-43\gamma^2/30 .
 \end{array}                                                           \tag{7}
$$
Here are explicit reduction rules for verifying the calculation without solving for $f_2$. Integration by parts in its phase derivative gives the coefficient
$$
 B=-\lambda+2i\mu-(UL/2)'=x(1+u^2)/2-yuv/2-2iuL .
$$
Zero-mean primitives of the oscillatory parts of $X_1,X_2,B$ are respectively
$$
 \begin{aligned}
 H_1&=r+(x^2/2+y^2)G/3-xyJ_3/12,\\
 H_2&=-U+(x^2+y^2/2)J_3/6-xyG/6,\\
 H_3&=-xG/6-yJ_3/12-ixJ_3/3+2iyG/3 .
 \end{aligned}
$$
Hence, with $D=X_1 f_{1,x}+X_2 f_{1,y}-2iuL f_1-(UL/2)\mathcal D_1 f_0$,
$$
                    \mathcal S=\overline{H_1D_x+H_2D_y+H_3D}.           \tag{8}
$$
To obtain (7), expand this product, replace $v^2$ by $1-U^4/4$, then use $U^2=2u$. A monomial $U^m v^n r^l$ has zero mean if either $m+n$ or $n+l$ is odd, by the half-period shift or reflection at zero. With $M_j=\overline{u^j}$ the remaining rules are
$$
 \begin{aligned}
 M_0&=1,\qquad M_1=\gamma,\qquad M_{j+2}=\frac{2j+1}{2j+3}M_j,\\
 \overline{r G u^j}&=-\frac{M_{j+2}-\gamma M_{j+1}}{j+1},\\
 \overline{r^2}&=h,\qquad \overline{r^2 u}=\gamma h,\qquad
 \overline{r^2 u^2}=(h+2\overline{r(u-\gamma)G})/3 .
 \end{aligned}
$$
They follow by differentiating $G u^j$, $r u^{j+1}$, $r^3$ and $r^2G$. No higher powers of $r$ or higher moments with $r^2$ occur in (8). The accompanying [exact arithmetic check](verify_selected_eccentricity.py) recomputes the cubic and the final polynomial directly from these reductions. It uses only Python's standard library with rational coefficients, treating $\gamma,h$ as formal variables. Its scope is the algebra in Sections 2 and 3.

We next integrate $e^{2i\psi}\mathcal S/w$ along the averaged flow. Up to a time shift and plane rotation, any nondegenerate positively oriented orbit of (4) has the form
$$
 \Pi=M(\cos\xi+it\sin\xi),\qquad
 Y=\sqrt c\,M(\sin\xi-it\cos\xi),\qquad
 \xi=\omega\sigma,\qquad 0<t\le1 .
$$
Here $M$ is the maximum length of $\Pi$. The direction $\psi=\arg\Pi$ obeys $d\psi/d\sigma=\omega M^2t/w$. Writing
$$
             a_0=\frac{\sqrt c(1-t^2)}{2t},\qquad
             d_0=\frac{\sqrt c(1+t^2)}{2t},
$$
we have $x=a_0\sin(2\psi)$ and $y=-d_0+a_0\cos(2\psi)$. Thus, over one half revolution,
$$
 \int\frac{e^{2i\psi}}w\mathcal S\,d\sigma
   =\frac{i\pi a_0}{\omega M^2t}\mathscr Q(a_0^2)
   =\frac{i\pi}{2\omega\sqrt c\,M^4t^2}\mathcal E\,\mathscr Q(a_0^2).      \tag{9}
$$
Indeed the real part integrates to zero by reflection. The imaginary part after removing the factor $\pi a_0/(\omega M^2t)$ is
$$
 \frac{A_1+B_1+c(A_3+3B_3)}2
       +\frac{3A_2+5A_3+B_2+15B_3}{8}a_0^2,
$$
using $d_0^2=c+a_0^2$. Substitution of (7) gives (1). The second expression in (9) is covariant under arbitrary plane rotation and holds for any starting point. For the opposite orientation the sign of $i$ in that expression reverses by conjugation. For the displayed axes and the quarter turn from $\xi=0$ to $\pi/2$, the imaginary part is exactly half its value in (9), since the imaginary integrand takes equal values at $\psi$ and $\pi-\psi$.

## 4. Construction with two reflection points

Use $b=0$ and the initial data
$$
         \phi=\psi=x=0,\qquad w=1,\qquad y=-\sqrt c\,t
$$
at a variable scale $R$. Take $t$ near $t_*$ and $N=jP/2$ with $j$ a large integer. We use $H=\varepsilon N$ as the second free parameter. In the averaged motion $M=1$ and $\xi$ starts at zero. The first positive zero of $x$ occurs at $\xi=\pi/2$, where $\psi=\pi/2$, $w=t^2$ and $y=-\sqrt c/t$. The corresponding value of $H$ is
$$
                  H_0(t)=\int_0^{\pi/(2\omega)}w\,d\sigma
                       =\frac{\pi(1+t^2)}{4\omega}.
$$
The zero is transverse in $H$, since $dH/d\sigma=w>0$ at the endpoint and $x=a_0\sin(2\psi)$ with $a_0>0$ and $\psi_\sigma>0$ there.

Use the actual endpoint at phase $N$ in (3). By the first derivative averaging in Section 1, for all large $j$ the equation $x(N)=0$ admits a smooth solution $H=H_j(t)$ near $H_0(t)$ on a fixed closed interval about $t_*$. These functions converge in first derivatives as well as in value. This follows by taking an interval small enough that the limiting partial derivative in $H$ is bounded away from zero in a neighborhood of the graph and using the implicit function theorem there.

It remains to set the actual angle of $e$ to $\pi/2$. The initial $\mathcal C$ is real by (6). At the endpoint $\mathcal C$ is $e^{2i\psi}$ times a real number tending to $-c(1-t^2)$, bounded away from zero near $t_*$. By (5) and the averaging argument applied to the appended integral, along the graph $H_j(t)$ one has
$$
 \frac{\operatorname{Im}(\mathcal C_{\rm end}-\mathcal C_{\rm start})}
      {\varepsilon^2}
     \ \longrightarrow\
        \frac{\pi a_0}{2\omega t}\mathscr Q(a_0^2)                      \tag{10}
$$
in value and first derivative. In this formula $\varepsilon=H_j(t)/N$ and the division is exact before averaging. The limiting right side has a simple zero at $t_*$. Hence for every large $j$ there is a unique nearby $t_j\to t_*$ making the left side zero. Since the lifted endpoint angle is near $\pi/2$, it is exactly $\pi/2$.

To see the exact return, the field in (3) is reversible at each of the two endpoints under reflection of time and the transformation
$$
 (x,y,w,\psi,\phi)\longmapsto
       (-x,y,w,2\psi_{\rm end}-\psi,2\phi_{\rm end}-\phi)
$$
with the corresponding endpoint values. Indeed $2\phi_{\rm end}$ is a multiple of $P$, and $u,U$ are even and $v$ is odd. Reflecting the first arc at its far endpoint gives a support return with phase increment $jP$ and rotation of $e$ by $\pi$. The support rotation is also $\pi$ since the angle from $e$ to $T=ue-vJe$ returns as a real angle in $[-\pi/2,\pi/2]$, with $Je=ie$. A second support period gives a closed curve of turning number one. On each phase period $U$ has two simple zeros, for a total of $4j$ on this closed curve.

Here $R=\sqrt{N/H_j(t_j)}\to\infty$. The averaging and reflections give $A/R\to1$, $\min |S|/A^2\to t_*^2$ and the indicated ellipse as the limit. The scaled support period tends to
$$
             T_{t_*^2}=\int_0^{\pi/\omega}
                     \sqrt{\cos^2(\omega\sigma)+t_*^2\sin^2(\omega\sigma)}
                     \,d\sigma .
$$
This is the least positive slow-time period of the nonconstant limiting stress. A proper divisor period would be at most half as long. Its scaled length could not tend to zero by [the short-period result](ShortPeriodClassification.md), since the limit is noncircular. Any positive subsequential limit would give a smaller period of the limiting stress. Thus the displayed support return is primitive for large $j$. The first closed period consists of two such returns, and the embedding assertion follows from the turning-one conclusion of [ShortPeriodClassification.md](ShortPeriodClassification.md).

## 5. Necessity of the selected eccentricity

Return to $R=A$ and a sequence as in the selection assertion. Omit members of the two short-period families. A reflection of the plane changes the signs of the rotation and of $b$, so after passage to a subsequence we may take $\alpha=n\pi$ with $n$ fixed and positive. Zero rotation is excluded at high stress by [the turning estimate](ShortPeriodClassification.md). By the same reference $\ell/A$ is bounded above and bounded away from zero. The slow limit is a nondegenerate ellipse, and the direction of $\Pi$ makes exactly $n$ half turns in the limiting interval by uniform convergence of this direction and lifting of the relative angle. The entire interval repeats the support data and $e^{2i\psi}$. Thus the change of $\mathcal C$ over the actual interval is zero.

Take the representative starting at a phase section $\phi=0\bmod P$. The full phase increment is $N=jP$ for some integer $j\to\infty$, and $H=\varepsilon N$ stays bounded and bounded away from zero by (3) and the stress bounds. The residual integral after division of (5) by $\varepsilon^2$ converges to the integral in (9) times $n$. Indeed for the mixed case the exact integrand includes an additional term $O(|b|/\varepsilon^2)$, which tends to zero by [ExponentialPitch.md](ExponentialPitch.md). Section 1 applies in the phase variable, and the limiting size in the chosen scale is $M=1$. Thus either $t=t_*$ or $t=1$.

### The circular limit outside the short families

Suppose now that the latter case occurs, so the limiting motion is a circle. Write $Z=(x,y,w)$ and $Z_*=(0,-\sqrt c,1)$. All points in the chosen period have $Z\to Z_*$ uniformly, and $H\to n\pi/\omega$.

For fixed members of this sequence define a function $I_j(Z)$ of the initial section data near $Z_*$, with $\psi=0$ initially. This is the change of $\mathcal C$ over phase length $jP$, divided by $\varepsilon^2$, keeping the member's $\varepsilon,b$ fixed. The averaging argument on (5) gives convergence in first derivatives to
$$
 I_\infty(Z)=\int \frac{e^{2i\psi}}w\mathcal S(x,y)\,d\sigma
              \quad\text{over}\quad \int w\,d\sigma=n\pi/\omega        \tag{11}
$$
along the averaged orbit with these initial data. Only derivatives in $Z$ are needed here. The mixed error and its first derivatives tend to zero uniformly because $|b|/\varepsilon^2\to0$ and the phase-time variational equations are uniformly bounded over the fixed $q$ interval. Each actual section point $Z_k$ of this period is a zero of $I_j$, since changing the initial angle to zero multiplies the residual by a unit complex number.

Let $F_j$ denote return over a single phase increment $P$ in the three variables $Z$. The leading field in phase time is
$$
             G(Z)=\frac1w\left(\gamma+\frac{x^2-y^2}{3},
                                 \frac{2xy}{3},-\frac{2xw}{3}\right).
$$
The one-period integral equation gives $F_j=I+\varepsilon P(G+o(1))$ in first derivatives, where $I$ denotes the identity map. Take the cyclic list of increments $\Delta_k=Z_{k+1}-Z_k$. If all vanished, this would be a short-family member by [the phase fixed point argument](ShortPeriodClassification.md). Thus $M_j'=\max|\Delta_k|>0$. Cyclically shift the list so that the maximum occurs at $k=0$. Passing to a subsequence, $\Delta_0/M_j'\to d$ with $|d|=1$. Since $I_j(Z_0)=I_j(Z_1)=0$, first derivative convergence gives
$$
                            D I_\infty(Z_*)d=0 .                       \tag{12}
$$

The direction $d$ preserves the averaged size to first order. To see this, $E=w(1+(x^2+y^2)/c)$ and $DE\,G=0$. Also $G(Z_*)=0$, hence $DE(Z_*) DG(Z_*)=0$. By the mean value formula,
$$
 \Delta_{k+1}-\Delta_k=\varepsilon P (DG(Z_*)+o(1))\Delta_k
$$
uniformly over the list. Therefore all $DE(Z_*)\Delta_k/M_j'$ differ by $o(1)$, since $j\varepsilon$ is bounded. Their sum is zero, so $DE(Z_*)d=0$.

For the oscillator the integral of $w\,d\sigma$ in one half revolution is $\pi E/(2\omega)$, independently of the initial point. Consequently in the derivative of (11) along $d$ one can replace the integration interval by exactly $n$ half revolutions. At $Z_*$ the lengths agree, and their first derivatives along $d$ agree by $DE(Z_*)d=0$. By (9) this gives
$$
         D I_\infty(Z_*)d=\frac{i n\pi}{2\omega\sqrt c}
                              \mathscr Q(0)\,D\mathcal E(Z_*)d .
$$
Only continuity of the scalar factor in (9) at the circle is needed because $\mathcal E(Z_*)=0$. With $\psi=0$ initially,
$$
             D\mathcal E(Z_*)d=-2i\sqrt c\,(d_x+i d_y).
$$
If this vanished then $d_x=d_y=0$ and the size condition would give $d_w=0$. This contradicts $|d|=1$. Since $\mathscr Q(0)<0$, (12) is impossible.

This excludes the circular limit outside the two short families. All noncircular subsequential limits now have the same axis ratio $t_*$ and maximum $|\Pi|=1$, proving the selection assertion.
