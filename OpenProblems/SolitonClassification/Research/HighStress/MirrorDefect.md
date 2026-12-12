# One analytic equation for all the noncircular elliptic limits

We study the part of [ThreeShapes.md](ThreeShapes.md) where the limiting ellipse is noncircular. We **do not assume a reflection**. The rotation parameter is an unknown and is recovered along with the shape. The main point is to reduce the remaining classification to zeros of one real function rather than zeros of several exponentially small errors. The reduction also gives an exponential estimate for differences of geometric integrals, including differences between the two known elliptic shapes.

Normalize the generator to $a^2+b^2=1$, $a>0$. Use positive turning and count shapes up to similarities, including reflections, and reparametrization. Fix a positive integer $n$. The least support period under consideration has stress direction increment $n\pi$ and fast phase increment $mP$, where $\gcd(m,n)=1$. As in [ThreeShapes.md](ThreeShapes.md), these integers correspond to a primitive closed curve of turning $N$ with $2M$ inflections by
$$
 (N,M)=
 \begin{cases}
   (n/2,m)& n\ \text{even},\\
   (n,2m)& n\ \text{odd}.
 \end{cases}
$$
The scale in this note is $R=\sqrt{mP}$, **independent of the member of a given pair**. Here $P$ is the period of the unit oscillator. Write $\varepsilon=R^{-2}$.

## Theorem

For each fixed $n$ and all sufficiently large coprime $m$ there are two real analytic functions $\beta_m(s),\lambda_m(s)$ on the circle $\mathbb R/\pi\mathbb Z$. Both are odd, have period $\pi/m$, and extend holomorphically with uniform bounds to $|\operatorname{Im}s|<\rho_0$ for some $\rho_0>0$ independent of $m$.

1. The shapes with noncircular, nondegenerate elliptic limit correspond bijectively to the roots of
   $$
            \lambda_m(s)=0,\qquad 0\le s\le\frac{\pi}{2m}.              \tag{1}
   $$
   The representative with this marking has $b=\varepsilon^2\beta_m(s)$. Reflection can change its sign. The two endpoints are exactly the shapes with a mirror. Interior roots are pure expanders precisely when $\beta_m(s)=0$ as well. Thus for a fixed pair the number of these shapes is finite unless $\lambda_m$ vanishes identically, in which case there is a full interval of pairwise distinct shapes.
2. For $0<\rho<\rho_0$ write
   $$
          \lambda_m(s)=\sum_{j\ge1} d_{j,m}\sin(2mj s).
   $$
   If there are at least $k$ distinct additional shapes, then for $1\le j\le k$
   $$
                   |d_{j,m}|\le C_{k,\rho}\exp[-2\rho m(k+1)].          \tag{2}
   $$
   The same assertion holds for the coefficients of $\beta_m$ if at least $k$ additional shapes are pure expanders. In particular, a sufficiently large first harmonic relative to the indicated second-harmonic scale suffices for completeness of the two mirror shapes.
3. For the same $(n,m)$, **any two** of the shapes in (1) differ by at most $C_\rho e^{-2\rho m}$ in their length divided by $R$, bending energy divided by $R^3$, and signed area divided by $R^2$. This assertion also holds for a class of analytic integral observables specified in Section 5.

The limiting description in part 1 has the following precise scope. All the constructed solutions have $\min|S|/\max|S|\to t_*^2$, where $t_*$ is the axis ratio in [SelectedEccentricity.md](SelectedEccentricity.md). Conversely, fix $0<\delta<t_*^2$. Among primitive profiles with bounded turning, sufficiently large maximum stress and $\min|S|/\max|S|\ge\delta$, (1) exhausts everything outside the known short-period families. This last assertion uses the selection and exact period results, and the constants may depend on the fixed turning bound and $\delta$. By [StressGap.md](StressGap.md) one may instead impose the bound $\min|S|>K A^{2/3}$ there for a sufficiently large fixed $K$, with $A^2=\max|S|$.

No lower bound on a nonzero harmonic is asserted. In particular, the theorem does not exclude interior roots of (1).

## 1. Coordinates and the three corrected quantities

We use Sections 1–3 of [SelectedEccentricity.md](SelectedEccentricity.md), with their choice of the origin of the fast phase. In complex notation put
$$
 Y=X/R,\qquad \Pi=\sqrt w\,S/|S|,\qquad w=|S|/R^2,\qquad
 z=Y/\Pi=x+iy,\qquad \psi=\arg\Pi,\qquad d(s_{\rm arc}/R)=\sqrt w\,d\sigma .
$$
The stress is $S=(k^2/2)T+k_{s_{\rm arc}}N_{\rm left}$. Let $U''=-U^3/2$, $U(0)=\sqrt2$, $U'(0)=0$, $u=U^2/2$, $v=U'$, $\gamma=\overline u$, $c=3\gamma$, $\omega=\sqrt{\gamma/3}$, where bars on scalar phase functions mean period averages. The variables satisfy $k/R=\sqrt w\,U(\phi)$, $k_{s_{\rm arc}}/R^2=w v(\phi)$. With $d=a+ib$, $L=\operatorname{Re}(dz)v+\operatorname{Im}(dz)u$, the exact slow field and phase speed are
$$
       (Y,\Pi)_\sigma=F_b=(\Pi(u-iv),\ \Pi(-v/2-iu)L),\qquad
       \phi_\sigma=w/\varepsilon+UL/2.                                \tag{3}
$$
The phase mean of $F_b$ is $(\gamma\Pi,-dY/3)$. In real coordinates all coefficients are real analytic in the state on $w>0$. Below, complexification always means analytic continuation of real coordinates, including the real-coordinate polynomials for norms and determinants.

Use the oscillator coordinates
$$
 \Pi=e^{i\theta}B(\cos\xi+it\sin\xi),\qquad
 Y=\sqrt c\,e^{i\theta} B(\sin\xi-it\cos\xi),\qquad B>0,\quad 0<t<1.
$$
The two scalars
$$
 E=|\Pi|^2+|Y|^2/c=B^2(1+t^2),\qquad
 J=\det(Y,\Pi)=\sqrt c\,B^2t
$$
are coordinates in place of $B,t$, since $J/E=\sqrt c\,t/(1+t^2)$ is strictly increasing with positive derivative. The uncorrected complex quantity
$$
                  \mathcal E=c\Pi^2+Y^2=cB^2(1-t^2)e^{2i\theta}
$$
specifies $\theta$ modulo $\pi$. Modulo the overall sign of $(Y,\Pi)$ the phase $\xi$ is also defined modulo $\pi$, as is
$$
             \alpha=\xi+\frac{1-t^2}{2(1+t^2)}\sin(2\xi).
$$
Indeed, after finding $\theta$, the real and imaginary parts of $e^{-i\theta}\Pi/B$ recover $\xi$ up to that sign. The derivative $\partial_\xi\alpha=2w/E$ is positive. In the averaged evolution at $b=0$, $\xi_\sigma=\omega$ and $E,J,\theta$ are constant. With clock $h=\varepsilon\phi$ the averaged speed is $\alpha_h=2\omega/E$.

We need the following two-order observation. For $Q=E,J,\mathcal E$ let $\mathcal D_b$ denote differentiation along (3) with the leading term $(w/\varepsilon)\partial_\phi$ omitted. At $b=0$ the mean of $\mathcal D_0 Q$ vanishes. Let $Q_1,Q_2$ be zero-mean primitives given by
$$
             w\partial_\phi Q_1=-\mathcal D_0Q,\qquad
             w\partial_\phi Q_2=-\mathcal D_0 Q_1.
$$
For the second primitive, $\phi\mapsto P/2-\phi$ preserves $u,v$ and negates $U$. Hence $\mathcal D_0$ commutes with pullback by this transformation and $Q_1$ is odd under it, proving the required vanishing average. Define
$$
                   Q_c=Q+\varepsilon Q_1+\varepsilon^2 Q_2 .
$$
In particular $\mathcal E_c=\mathcal C$ is exactly the correction used in (5) of [SelectedEccentricity.md](SelectedEccentricity.md), by uniqueness of the two primitives. The real quantities $E_c,J_c$ are rotation invariant and $\mathcal E_c$ has rotation weight two. Under the reversing transformation
$$
        (Y,\Pi,\phi)\longmapsto(-\overline Y,\overline\Pi,-\phi)
$$
the first two are even and the last is conjugated. Here the bars denote complex conjugation. This follows from anticommutation of $\mathcal D_0$ and $\partial_\phi$ with this pullback and uniqueness of the zero-mean primitives. In particular $\overline{\mathcal D_0 E_2},\overline{\mathcal D_0 J_2}$, with phase averaging now understood, are odd under the slow reversal. They are rotation invariant. Their integrals in $d\sigma$ vanish along any integer number of half revolutions of the averaged oscillator, by $\xi\mapsto-\xi$ and periodicity.

In the rest of the proof set $b=\varepsilon^2\beta$, $a=\sqrt{1-b^2}$. With a bounded parameter $\beta$, uniformly in compact subsets as above,
$$
   (Q_c)_\sigma=\varepsilon^2
          \left(\mathcal D_0 Q_2+\beta\,\partial_b\mathcal D_bQ|_{b=0}
                          +O(\varepsilon)\right).                     \tag{4}
$$
This follows by direct differentiation. The phase means of the terms multiplying $\beta$ for $E,J,\mathcal E$ are, respectively,
$$
            -2J/3,\qquad -|Y|^2/3,\qquad -2ic\Pi Y/3 .                 \tag{5}
$$
The last one integrates to zero on every averaged half revolution since $(Y^2)_\sigma=2\gamma Y\Pi$ there.

Use exact coordinates
$$
              (\alpha,e,j,\vartheta)
             =(\alpha,E_c,J_c,\tfrac12\arg\mathcal E_c).
$$
They are nonsingular for small $\varepsilon$ near any compact family of the stated ellipses by the inverse function theorem, uniformly in the phase. The argument coordinate is taken modulo $\pi$ and increments use its continuous lift. In particular $(\vartheta)_\sigma$ is one half the imaginary part of $(\mathcal E_c)_\sigma/\mathcal E_c$. At $\phi=0\bmod P$ reversal acts as
$$
       \mathcal R(\alpha,e,j,\vartheta)=(-\alpha,e,j,-\vartheta).
$$
On lifts we can work with $\alpha\in\mathbb R$ since the slow fields are periodic in this coordinate of period $\pi$. They are independent of $\vartheta$ by rotation equivariance.

## 2. An auxiliary return with one scalar error

Let $F$ be the exact map for one phase increment $P$, from $\phi=0\bmod P$ back to that section, in the coordinates just defined. The total time in the clock $h$ for $m$ steps is one. Define
$$
   T_\lambda(\alpha,e,j,\vartheta)
       =(\alpha,e,j+\varepsilon^2\lambda/(2m),\vartheta),\qquad
   G_{\beta,\lambda}=T_\lambda F T_\lambda .
$$
The auxiliary translations do not alter the differential equation between sections. In particular $\lambda=0$ is exactly the original problem. The two translations are split equally to ensure the exact identity
$$
         \mathcal R G_{\beta,\lambda}\mathcal R
                         =G_{-\beta,-\lambda}^{-1}.                    \tag{6}
$$
For $F$ this is time reversal in (3) with complex conjugation of the generator. For the translation it follows because $j$ is even under $\mathcal R$.

Starting at $(\alpha_0,e_0,j_0,0)$ let the subscript $i$ denote the $i$th iterate of $G_{\beta,\lambda}$. At fixed $s$ use the five unknowns $\alpha_0,e_0,j_0,\beta,\lambda$. The equations imposed are
$$
 \begin{aligned}
     &\frac1m\sum_{i=0}^{m-1}(\alpha_i-i n\pi/m)=s,\qquad
                     \alpha_m-\alpha_0=n\pi,\\
     & \frac{e_m-e_0}{\varepsilon^2}=0,\qquad
       \frac{j_m-j_0}{\varepsilon^2}=0,\qquad
       \frac{\vartheta_m}{\varepsilon^2}=0.                            \tag{7}
 \end{aligned}
$$
Thus the slow phase label is an average of the list and changes by a constant under cyclic permutation. Using just the first point's slow phase would not have this property.

We claim there is a unique solution of (7) close to
$$
    \alpha_0=s,\qquad e_0=E_*=\frac{2\omega}{n\pi},\qquad
    j_0=\frac{\sqrt c E_*t_*}{1+t_*^2},\qquad \beta=\lambda=0            \tag{8}
$$
for all large $m$. The neighbourhoods can be fixed, uniformly for $s$ real modulo $\pi$, and the solution is analytic on a complex strip of fixed width about the real $s$ axis. The components, with $\alpha_0-s$ replacing $\alpha_0$, are bounded there independently of $m$.

### Convergence of the equations

We give the estimates explaining both the division by $\varepsilon^2$ and the uniform strip. On each continuous segment the exact equation in $h$ has right side
$$
                     F_b/(w+\varepsilon UL/2)
$$
for $(Y,\Pi)$. There is a fixed compact neighbourhood of the real initial set (8) whose unperturbed averaged solutions on $0\le h\le1$ lie in a compact set of nondegenerate noncircular ellipses with $w$ bounded below. One may take a slightly larger such set for estimates. All inversions and divisions mentioned above have bounded derivatives in fixed complex neighbourhoods of these sets. This follows from compactness, nonvanishing denominators and the nonsingular real coordinate changes. For lifted angles the estimates concern bounded intervals, or use a finite set of overlapping charts. The corrected coordinates differ from their $\varepsilon=0$ versions by $O(\varepsilon)$ with their state derivatives in the same neighbourhoods, shrinking the neighbourhoods once. Each artificial translation therefore changes the original state by $O(\varepsilon^2/m)$ in these local charts with compatible lifts.

The periodic part of the leading vector field in $h$ minus its phase mean has a bounded phase primitive with bounded state derivatives. Integrating its derivative along the path costs $O(\varepsilon)$ in total error since $\phi=h/\varepsilon$, the continuous pieces have uniformly bounded first derivatives, and the sum of the jump sizes is $O(\varepsilon^2)$. In detail the endpoint terms telescope except at the translations, where the primitive difference is at most a constant times the jump size. The same argument applies to all the leading observables in (4) divided by $w$, and to the angular derivative after division by $\varepsilon^2$. The vector field remainder before averaging is $O(\varepsilon)$. The integral equation with these bounds and Gronwall thus gives uniform $O(\varepsilon)$ convergence to averaged motion, up to an exit from the enlarged set, which the bound excludes. These estimates work on a fixed small complex neighbourhood of the real input set as well. The coefficients are holomorphic in the complexified state and parameters, with real fast phase, and the averaged solutions stay inside the larger neighbourhood by continuous dependence. Holomorphic dependence for the finite-time flows follows, for example, by uniform Picard iteration on short intervals. The uniform error bounds on this neighbourhood imply first derivative convergence on a smaller one by Cauchy's formula. The first equation of (7) uses the ordinary equally spaced Riemann sum of the limiting linear function of $h$.

Consequently the first two left sides before subtraction of the target values converge to
$$
             \alpha_0+\tfrac12(2\omega/e_0-n\pi),\qquad 2\omega/e_0 .
$$
For the last three equations one applies (4), adding exactly $\lambda$ in the fourth equation from the translations. For identifying the derivative matrix, restrict the limit to $e_0=E_*$. The averaged interval now contains exactly $n$ half revolutions. Reversal of the two real mean terms, (5), and (9) of [SelectedEccentricity.md](SelectedEccentricity.md) give the remaining three limits
$$
       -\frac{2 n\pi j_0}{3\omega}\beta,\qquad
       \lambda-\frac{n\pi c E_*}{6\omega}\beta,\qquad
       \frac{n\pi}{4\omega\sqrt c\,B^4t^2}\,
                 \mathscr Q\left(\frac{c(1-t^2)^2}{4t^2}\right).        \tag{9}
$$
Here $B,t$ correspond to $E_*,j_0$ and $\mathscr Q$ is the affine polynomial in (1) of that paper. In the second expression the mean of $|Y|^2$ over a half revolution is $c E_*/2$. In the last expression the complex drift is divided by the constant $\mathcal E$ along the limiting orbit and its imaginary part is halved. There is no residual $\beta$ dependence there by (5). The artificial translations have no effect on $\vartheta$ by definition.

The phase-speed equation fixes $e_0$ transversely and the mean equation fixes $\alpha_0$. On this slice the first two expressions in (9) fix $\beta,\lambda$ transversely since $j_0>0$, and the last fixes $j_0$ transversely because $\mathscr Q$ has positive slope, $0<t_*<1$, and $j_0$ increases with $t$. Thus the full limiting Jacobian is invertible at (8). The convergence including derivatives just proved yields the claim by the implicit function theorem. More explicitly, work in the unknowns with $\alpha_0-s$ in place of $\alpha_0$. The limiting root is constant in $s$, and the derivative matrices there have uniformly bounded inverses. On a fixed small complex ball around it, multiplication of the equations by the inverse limiting matrix and subtraction from the identity gives a contraction of norm at most $1/2$ in the derivative, uniformly for all large $m$ and $s$ in a sufficiently narrow fixed strip. The displacement of the center tends uniformly to zero. Iteration gives a unique root on that ball, holomorphic in $s$. This also gives uniform convergence of the roots to (8) and reality for real $s$.

## 3. Symmetry, cyclic shift and exhaustiveness

Write $\beta_m(s),\lambda_m(s)$ for the last two parameters on this solution. Adding $\pi$ to every $\alpha_i$ adds $\pi$ to $s$, leaving these parameters unchanged. For a cyclic shift by one step, extend the list by
$$
    \alpha_{i+m}=\alpha_i+n\pi,\qquad
    (e_{i+m},j_{i+m},\vartheta_{i+m})=(e_i,j_i,\vartheta_i).
$$
This is a trajectory of the same map by (7). Change the common angle origin to make the new initial $\vartheta$ zero. The mean label increases by $n\pi/m$. The shifted solution remains in the uniqueness neighbourhood for its new label, by convergence to the averaged orbit along the entire list. Hence both parameters have period $n\pi/m$ and therefore period $\pi/m$. Reversal as in (6) sends the list to the reversed list with $\alpha_i$ changed to $-\alpha_{-i}$, and similarly for $\vartheta$. The mean label changes to $-s$ since $\alpha_i-i n\pi/m$ is periodic in the integer index. Both parameters change sign. This proves the asserted parity and periods, which also hold in the complex strip by continuation.

If $\lambda_m(s)=0$, concatenating the continuous segments gives an actual solution. Equality of the corrected quantities and the return of the slow phase imply $(Y,\Pi)_{\rm end}=(-1)^n(Y,\Pi)_{\rm start}$. Indeed in the original angles we have a lift of $\xi$ advancing by $n\pi$ and a lift of $\theta$ returning without a turn, since the change of angle from the correction is a small single-valued periodic function. Thus the lifted increment of $\arg\Pi$ is $n\pi$, and the frame has the same increment since the angle from $\Pi$ to $T$ is a periodic real function of $\phi$ in $[-\pi/2,\pi/2]$. The support closes geometrically over one interval for $n$ even and two for $n$ odd. The phase is increasing, and the number of curvature zeros is twice the number of phase periods, all simple. Coprimality gives both primitivity and the least support period. Indeed any smaller geometric period would divide both $M$ and $N$, and a proper support divisor would divide $m$ and have rotation $n\pi$ divided by that divisor count. In the latter case one must also exclude a nonintegral half turn. This follows either from Section 2 of [ThreeShapes.md](ThreeShapes.md), or from the following observation. A support return preserves $E,J$ and $\alpha\bmod\pi$, which are unaffected by spatial rotation. The lift increment of $\alpha$ between repeated support states must therefore be an integer multiple of $\pi$, excluding a proper divisor by $\gcd(m,n)=1$. Convergence to (8) and the averaged motion implies the claimed stress ratio.

Conversely, take any sequence of the non-short solutions under the hypotheses of the theorem with maximal stress tending to infinity. Pass to a subsequence fixing $n$. By [ThreeShapes.md](ThreeShapes.md) and [SelectedEccentricity.md](SelectedEccentricity.md) the least support interval has the stated $(n,m)$, $m\to\infty$, and tends, in the maximum-stress scaling, to $n$ half revolutions of an ellipse of ratio $t_*$. In that scaling $mP/A^2$ tends to $n\pi(1+t_*^2)/(2\omega)$ by integration of $w\,d\sigma$. Therefore rescaling by $R$ as here gives exactly the size $E_*$ in (8). Also $\beta=b/\varepsilon^2\to0$ by [ExponentialPitch.md](ExponentialPitch.md). Choose an initial phase section and rotate the plane to set $\vartheta_0=0$. The lifts of $\alpha,\vartheta$ have increments $n\pi,0$ by convergence and the exact support return. With $\lambda=0$ this list solves (7) at its mean label, and its initial data converge to (8) relative to this label. Uniqueness applies. This sequential argument gives exhaustiveness above a fixed threshold.

For fixed positive turning, changes of the initial section preserving orientation are cyclic shifts. The choice of $\vartheta_0=0$ removes rotations up to overall sign, and that sign is an allowed rotation. Reversing the arclength while reflecting the plane acts by (6) up to these choices. These are all identifications. To justify the normalization for arbitrary similar images, use the analytic lifting argument of Section 3 of [ThreeShapes.md](ThreeShapes.md). The difference of two similarity generators for one image is an affine field $(\mu I+\nu i)X+v$ tangent to it everywhere. If $\mu\ne0$, at a point of maximum distance from the zero of that field its radial component is nonzero, impossible. If $\mu=0$, only a circle or a line can admit a nonzero such tangent field, also excluded here. Thus the generators coincide after transformation and the normalization fixes size and center. The possible section labels of one shape are precisely $s$ modulo $\pi/m$ and its negative. A reflected parametrization agrees with an orientation-preserving identification exactly when $s=-s\bmod \pi/m$. This gives precisely the two endpoint mirror marks in (1) and proves the bijection. In particular the oddness of $\beta_m$ at both endpoints is consistent with exact dilation there.

## 4. Higher harmonics required by additional shapes

For either of the odd functions $f=\lambda_m,\beta_m$, uniform boundedness on the strip and translation of the Fourier integral to imaginary height $\pm\rho$ give
$$
              |d_{j,m}|\le C_\rho e^{-2\rho m j}.
$$
The statement for $\beta_m$ uses its own sine coefficients. For $0<s<\pi/(2m)$ put $x=\cos(2ms)$. Dividing by $\sin(2ms)$ gives
$$
           \frac{f(s)}{\sin(2ms)}
              =\sum_{j\ge1} d_{j,m}\,U_{j-1}^{\rm Ch}(x),
$$
where $U^{\rm Ch}_{j-1}(\cos q)=\sin(jq)/\sin q$. These are polynomials of respective degrees $j-1$. For fixed $k$, the tail from $j=k+1$ on has $C^{k-1}[-1,1]$ norm at most $C_{k,\rho}e^{-2\rho m(k+1)}$ for large $m$. For instance, the recurrence $U_{i+1}^{\rm Ch}=2x U_i^{\rm Ch}-U_{i-1}^{\rm Ch}$ bounds the sum of absolute coefficients by $3^{i+1}$ and differentiating up to $k-1$ times adds at most a polynomial factor in $i$. This suffices by the exponential bound.

With $k$ distinct interior roots, the polynomial of degree at most $k-1$ from the first $k$ terms interpolates the negative of that tail at $k$ points in $(-1,1)$. Its coefficients are bounded by the stated tail norm times a constant depending only on $k$, **without any lower bound on root separation**. Indeed the Newton divided differences of order $r$ are bounded by the supremum of the $r$th derivative divided by $r!$ by repeated Rolle's theorem, and the monic factors in the interpolation formula have roots in $[-1,1]$. Changing the fixed polynomial basis now proves (2). In the first harmonic case the absence of interior zeros also follows immediately from
$$
                  |d_{1,m}|>\sum_{j\ge2}j|d_{j,m}|.
$$
Analyticity on a neighbourhood of the entire real circle implies that infinitely many distinct roots for fixed $m$ force an identically zero function.

## 5. Integral quantities independent of the mark to exponential accuracy

Let $D$ be a scalar observable, analytic in the slow state, invariant under simultaneous plane rotations of $(Y,\Pi)$, and depending periodically on the real fast phase. Assume uniform bounds in a fixed complex neighbourhood of the limiting states and parameters. For example, polynomials in the real components of the rotated-frame data, including $u,v,U$ as coefficients, are allowed. To avoid orientation ambiguity for an observable that changes under reflection, evaluate it at the chosen representative in (1).

On the solution of (7) define the integral as the sum over all $m$ continuous segments, each with differential
$$
                    d\tau=\frac{\sqrt w}{w+\varepsilon UL/2}\,dh,
                  \qquad \tau=s_{\rm arc}/R .
$$
No contribution is assigned to the auxiliary translations. The sum is bounded holomorphic in the same strip, shrinking it once if necessary, since the total $h$ length is one and the uniform bounds of Section 2 hold. It has period $\pi/m$ by cyclic permutation of the list and rotation invariance. All its nonconstant Fourier modes have total absolute sum at most $C_\rho e^{-2\rho m}$, as in Section 4. Its values at any two roots differ by at most twice this bound. At a root the sum is the genuine support integral.

Taking $D=1$, $D=w u$ and $D=\det(Y,T)/2$ gives respectively the normalized length, bending and signed area contributions. The tangent is $T=(u-iv)\Pi/\sqrt w$. For a geometric period multiply the support integral by one or two according to the parity of $n$. The signed area is oriented with positive turning and uses the usual integral with multiplicity. All three quantities are unaffected by reflection combined with parameter reversal. This proves the third assertion.

This argument uses no assumed symmetry to create the auxiliary family. It gives neither a sign for the first Fourier coefficient nor an identity forcing it to vanish. Passing to any fixed algebraic order in $1/m$ alone cannot distinguish the integral values just estimated.
