# Which shapes can move by similarity in the phase limit?

We classify smooth centered similarity motions of the [effective equation](PhaseCoordinates.md)
$$
   X_t=-3\gamma r^{-2}(\xi/r)_a,\qquad X_a=r\xi,\qquad r>0,\quad |\xi|=1. \tag{1}
$$
Here $\gamma>0$ denotes the oscillator mean called $b$ in that note. The phase coordinate $a$ has fixed period $\mathcal P>0$.

**Theorem.** Every smooth immersed closed solution of (1) moving by dilations and rotations about a fixed center, up to a smooth family of arbitrary reparametrizations, traces an expanding ellipse, possibly multiply covered. For a noncircular ellipse the rotation is constant in time and the parametrization relative to the dilating shape is fixed. The fourth power of the scale is affine with positive slope. Conversely every centered nondegenerate ellipse, including the circle, admits such a motion.

The theorem permits a priori arbitrary dilation and angular speeds. It refers to the effective equation. The original free elastic flow has a different similarity equation, with additional oscillations and an axis selection mechanism. In particular this result does not assert that a noncircular ellipse is itself a similarity profile of the original flow.

## 1. Recovering the distribution of phase

Put the center at zero and write
$$
 X(a,t)=\lambda(t)R_{\theta(t)}Y(s(a,t)),\qquad |Y_s|=1,\quad s_a>0 .
$$
Take $s$ modulo a fixed arclength period $L$, allowing a multiple traversal, and use orientation to arrange $s_a>0$. Let $\nu=da/ds$ in these coordinates, so $\int_0^L\nu\,ds=\mathcal P$. Put
$$
 T=Y_s,\quad N=JT,\quad T_s=\kappa N,\quad h=Y\cdot N,\quad g=Y\cdot T,
 \qquad A=\lambda^3\lambda'/(3\gamma),\quad B=\lambda^4\theta'/(3\gamma).
$$
Then $h_s=-\kappa g$, $g_s=1+\kappa h$. From $r=\lambda/\nu$ and $\xi=R_\theta T$, the normal and tangent components of (1) become
$$
 Ah+Bg=-\kappa \nu^2,\qquad
 s_t=-\frac{3\gamma}{\lambda^4}(\nu\nu_s+Ag-Bh).                        \tag{2}
$$
In the second equation $s_t$ is evaluated at fixed $a$. Differentiating the inverse coordinate at fixed $s$ gives, with $\zeta=\nu^2$ and $C=\zeta_s/2+Ag-Bh$,
$$
 \nu_t=\frac{3\gamma}{\lambda^4}(\nu C)_s,\qquad
 \zeta_t=\frac{3\gamma}{\lambda^4}\big(\zeta_s C+2\zeta C_s\big).        \tag{3}
$$

Multiplying the normal equation by $\kappa$ and integrating gives $AL=\int\kappa^2\nu^2\,ds>0$ since a straight regular curve cannot close. Also $D=Ah+Bg$ has no zeros. Indeed
$$
          D_s=B-\kappa(Ag-Bh)=B+(Ag-Bh)D/\nu^2 .
$$
If $B=0$, one zero would force $D$ identically zero by linear uniqueness. Otherwise every zero is simple with the same crossing direction, impossible on a circle. Thus $\kappa$ is nowhere zero.

If $g$ vanishes identically, the curve already traces a centered circle. In that case $h,\kappa$ are constants, and (2) and the fixed phase period force $A$ constant. Otherwise set
$$
           f=-h/\kappa,\qquad l=-g/\kappa,\qquad \eta=B/A .
$$
The function $l$ changes sign since $g$ is the derivative of $|Y|^2/2$ and $\kappa$ has constant sign. The functions $f,l$ are independent because $f+\eta l$ is strictly positive. In particular the open interval
$$
        \mathcal I=\{v:f+vl>0\text{ everywhere}\}
$$
is nonempty and bounded in both directions.

## 2. The ratio of the two speeds cannot vary

Suppose $\eta$ is nonconstant. Since $\zeta=A f+B l$, (3) after multiplication by $\lambda^4/(3\gamma)$ has a right side homogeneous quadratic in $A,B$ with coefficients depending only on $s$. Evaluate at two fixed spatial points at which the rows $(f,l)$ are independent and solve for $A',B'$. There are real polynomials $P,Q$ of degrees at most two with
$$
 \frac{\lambda^4}{3\gamma}A'=A^2P(\eta),\qquad
 \frac{\lambda^4}{3\gamma}B'=A^2Q(\eta),\qquad
 \frac{\lambda^4}{3\gamma}\eta'=A[Q(\eta)-\eta P(\eta)] .
$$
Set $I(v)=\int_0^L\sqrt{f+vl}\,ds$. This is positive and real analytic on $\mathcal I$ by uniform positivity on compact subintervals and the power series for the square root. Since $\sqrt A I(\eta)=\mathcal P$, differentiation gives
$$
               2[Q(v)-vP(v)]I'(v)+P(v)I(v)=0.                          \tag{4}
$$
It first holds on the range of $\eta$, which contains an interval of positive length. By analyticity it holds on all of $\mathcal I$. The polynomial $Q-vP$ is not identically zero since $\eta$ varies. Hence $I'/I$ agrees with a rational function except at finitely many points.

At the right endpoint $v_+$ of $\mathcal I$, the function $F=f+v_+ l$ is nonnegative with at least one zero. It is not identically zero by independence, so $I$ has a finite positive limit. A rational logarithmic derivative cannot have a pole there, since integration of its leading pole term makes $\log I$ unbounded. Thus $I'$ is bounded near $v_+$.

On the other hand $l<0$ at every zero of $F$. The positive part of $l/\sqrt{f+vl}$ stays bounded as $v\uparrow v_+$ since $F$ is strictly positive on the compact set $l\ge0$. Near any zero $s_0$, $l$ is bounded above by a strictly negative constant and
$$
          f(s)+vl(s)\le C_1\big((s-s_0)^2+v_+-v\big)
$$
by smoothness and nonnegativity of $F$. Consequently $2I'(v)=\int l/\sqrt{f+vl}\,ds$ tends to minus infinity, a contradiction.

It follows that $\eta$ is constant. The fixed phase period now makes $A,B$ constant. In particular $(\lambda^4)'=12\gamma A>0$. The phase density $\nu$ is fixed and the inverse coordinate has the form $a(s,t)=a_0(s)+c(t)$ on a lift. By (3), $\nu C$ is spatially constant, say $H$, and the inverse of (2) yields $c'(t)=3\gamma H/\lambda^4$. For the circle one may choose $\theta$ constant by absorbing the rotation into the parametrization and then apply the same conclusion directly to (2).

## 3. A maximum principle on a single period

Use the fixed phase parametrization $Z(a_0)=Y(s)$ and write $R=|Z_{a_0}|$. Then $X=\lambda R_\theta Z(a-c(t))$. Set
$$
        \Pi=Z_{a_0}/R^2,\qquad Q=|\Pi|^2,\qquad d\sigma/da_0=R^2 .
$$
The profile equations in this clock are
$$
           Z'=\Pi,\qquad \Pi'=-AZ-BJZ+H\Pi/Q,\qquad Q>0.               \tag{5}
$$
In this section primes mean $\sigma$ derivatives. The functions $Z,\Pi$ are periodic with a common period. Introduce
$$
        j=B\det(Z,\Pi),\quad p=B Z\cdot\Pi,\quad E=Q+A|Z|^2 .
$$
Since $|Z|^2Q=\det(Z,\Pi)^2+(Z\cdot\Pi)^2$, differentiation gives exactly
$$
           E'=2(H-j),\qquad Q j'=j(H-j)-p^2.                          \tag{6}
$$
At a maximum of $(2j-H)^2$ either the maximum is zero or $j'=0$. In the latter case $j(H-j)=p^2\ge0$. In either case the maximum is at most $H^2$. Thus $j(H-j)\ge0$ everywhere and
$$
                 (HE)'=2H(H-j)\ \ge\ 2(H-j)^2.
$$
Periodicity forces $j=H$ pointwise, and (6) then forces $p=0$. Decomposing $BJZ$ along $\Pi,J\Pi$ gives $BJZ=H\Pi/Q$. Both extra terms in (5) cancel exactly. Hence
$$
              Z''=-AZ,\qquad
              Z(\sigma)=Z(0)\cos(\sqrt A\,\sigma)
                         +\frac{\Pi(0)}{\sqrt A}\sin(\sqrt A\,\sigma).
$$
The two coefficient vectors are independent since otherwise the velocity vanishes somewhere. If $B\ne0$, $p=0$ gives constant $|Z|$, hence a circle about the chosen center. Otherwise $B=H=0$. This proves necessity and the asserted absence of any drift relative to a noncircular ellipse.

Conversely choose any independent vectors $v,w$ and $A>0$. Put $Z=v\cos(\sqrt A\,\sigma)+w\sin(\sqrt A\,\sigma)$, $\Pi=Z'$ and $da_0/d\sigma=|\Pi|^2$. This gives a regular phase parametrization with period $\pi\sqrt A\,(|v|^2+|w|^2)$ per traversal, so $A$ can also be chosen to match a prescribed total phase period for any fixed multiplicity. Reversing the time change in (5) shows that $X(a,t)=(\lambda_0^4+12\gamma At)^{1/4}Z(a)$ in that parametrization solves (1).

## Verification

The [periodic scalar estimate](../../LengthGrowth/ActualFlow/PhaseTorque.lean), [profile equation and cancellation](../../LengthGrowth/ActualFlow/PhaseProfile.lean) and [explicit nondegenerate ellipse theorem](../../LengthGrowth/ActualFlow/PhaseEllipse.lean) are checked in Lean. In particular the Lean result starts at (5), derives $A>0$ there, solves the oscillator and excludes collinear axes. The [complete phase-coordinate classification](../EllipseConverse/README.zh.md) now includes both the reduction from (1) with arbitrary smooth relabeling and the converse construction. The proof replaces the analytic continuation in Section 2 with a [periodic contact argument](../PhaseDensity/README.zh.md), then constructs the [harmonic clock](../HarmonicMotion/README.zh.md). See the [earlier audit](LengthRecoveryVerification.json) and the [new audit](../EllipseConverse/verification.json).
