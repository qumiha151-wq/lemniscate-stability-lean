# A sixth-order determinant for a geometrically closed curve

Let $X$ be a smooth closed unit-speed immersed plane curve on its
periodic arclength lift. Let $k$ denote its signed curvature and put

$$
F=k''+\tfrac12 k^3,\quad f=k^2,\quad g=k',\quad h=k F''-k'F'+k^3F .
$$

For nonconstant $k$, the curve is a positive-dilation free-elastic
similarity profile exactly when the single Wronskian
$W=\det[(f,g,h)^{(i)}]_{i=0,1,2}$ vanishes everywhere. The positivity
test on the recovered rates follows from geometric closure. Constant
curvature closed immersions are circles with possible repeated traversal.
The criterion recognizes a supplied curve and leaves the enumeration of
all solutions of the closing conditions open.

The theorem `ClosedSimilarity.IntrinsicRecognition.smooth_closed_position_iff`
quantifies over the position coordinates of the supplied immersion, including
circles. Its right-hand side gives positive dilation, a rotation rate, and the
two Cartesian components of the translation term. For a smooth periodic
curvature with no prescribed closed immersion, the determinant instead gives
an exact scalar fit with real rates, which can both vanish.
[Both Lean equivalences](../../SolitonClassification/SmoothClosedDeterminant.lean) ·
[Kernel audit](ClosedDeterminantVerification.json)

## Regular points for a periodic curvature

Write $D=fg'-f'g$. A smooth nonconstant periodic curvature must have a
point with $D\ne0$. Suppose instead that $D=0$ everywhere. On a
connected component of $\{k\ne0\}$, the derivative of $k'/k^2$
vanishes, so $1/k$ is affine on the component. That component cannot have
a finite endpoint. At such an endpoint continuity would give $k=0$,
whereas the affine reciprocal has a finite limit there. Thus a nonempty
component is the real line. Its affine reciprocal has no zero on the
real line, so has zero slope. This contradicts nonconstant curvature.

## Continuing the stress system

Assume $W=0$. Near a regular point, the equations $h=af+bg$,
$h'=af'+bg'$ determine constant real coefficients $a,b$ by the
Wronskian identity. A regular point has $k\ne0$. With $H=(F'+b)/k$,
one obtains the stress equations

$$
k'=v,\qquad v'=F-k^3/2,\qquad F'=kH-b,\qquad H'=a-kF .
$$

These equations have a complete real-analytic solution from any initial
state for every $a,b\in\mathbb R$, including $a=b=0$. Indeed put
$U=(1+F^2+H^2)^{1/2}$ and $V=(1+v^2+k^4/4)^{1/2}$.
Differentiation gives

$$
|U'|=|aH-bF|/U\le \sqrt{a^2+b^2},
\qquad |V'|=|vF|/V\le U .
$$

Thus the four coordinates remain bounded on each bounded time interval.
Continuation and analytic regularity for an analytic ordinary differential
equation apply. Use the solution from the regular anchor as reference and
denote its curvature by $q$. It agrees with $k$ near the anchor.

The analytic function $D_q$ is nonzero at the anchor. At every point
therefore two derivative rows of $(q^2,q')$ are independent. Otherwise
there would be a nonzero *constant* linear combination of these two
functions whose every derivative vanishes at that point. Analytic
continuation would force $D_q=0$ everywhere. Similarly $q$ has only
finite-order zeros.

Let $E$ consist of points where the germs of $q$ and $k$ agree. At
any point in its closure, all their derivatives coincide. The independent
rows of $q$ there transfer to $k$. The smooth determinant lemma in
[the sixth-order recognition proof](SixthOrderRecognition.md) then gives a
constant fit $h=Af+Bg$ on a neighborhood. Its overlap with $E$
contains an open set on which the reference has two independent derivative
rows, forcing $A=a$, $B=b$.

At a boundary point where $k\ne0$, recover $H=(F'+b)/k$ immediately.
At a zero of order $m$, the matching reference jets show that $F'+b$
vanishes to order at least $m$. Smooth division by the common factor
$(s-t)^m$ extends the quotient across the point and gives exactly its
reference value there. Its derivative $a-kF$ extends by continuity.
Uniqueness of the stress equations gives agreement of curvature germs.
Thus $E$ is open, closed, and nonempty, hence is the whole line. In
particular the fitted scalar equation holds globally.

## How closure determines the sign

If $a=b=0$, let $T=(T_x,T_y)$ be the actual periodic unit tangent.
Direct differentiation of the stress equations and Frenet equations shows
that the two quantities

$$
U_0=F T_y+H T_x,\qquad V_0=H T_y-F T_x
$$

are constant. Then $F=U_0T_y-V_0T_x$ gives a pure translational normal
velocity. A closed free-elastic translator, including a stationary curve,
is impossible by the force-square and dilation identities. See the
[closed translator exclusion](../../SolitonClassification/NoClosedTranslators.lean).

Consequently $a^2+b^2>0$. The global scalar equation reconstructs a
periodic support for $k$. The strict dilation identity on that support
now implies $a>0$. The reconstructed curve can be placed at the given
point and tangent of $X$. The Frenet equations give equality everywhere.
Conversely the physical support equations give $h=af+bg$, hence $W=0$.

## The remaining enumeration

Normalize the dilation to one. Each candidate has one angular rate $b$, a
marked initial state $(k,k',p,q)$ in the support equations, and a positive
time $T$. The four state coordinates must return to their initial values,
and the curvature integral on $[0,T]$ must equal $2\pi m$ for an integer
$m$. A description by inequivalent closed curves also has to identify shifts
of the initial point, changes of orientation, and repeated traversals. The
determinant criterion tests a given smooth closed curve directly. The
enumeration asks which initial states and periods satisfy these global
conditions.
