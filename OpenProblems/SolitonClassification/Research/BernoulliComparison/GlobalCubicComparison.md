# A two-sided rigidity criterion for all closed similarity profiles

Let $X$ be a smooth closed immersed plane curve in arclength $s$, with oriented Frenet frame $T,N$, signed curvature $k$ and elastic force $F=k_{ss}+k^3/2$. Suppose $-F$ is the normal component of an infinitesimal similarity, allowing translation, dilation and rotation. Write

$$
                 G=kF-\frac5{18}k^4 .
$$

**Theorem.** If $G$ has one weak sign on the whole curve, its image is a circle or Bernoulli's lemniscate, with any covering multiplicity allowed. The noncircular case is a pure expander in centered coordinates. Equivalently, every other closed similarity profile has a nonempty open arc of each strict sign of $G$. There is no bound on energy, total turning or number of leaves, and no symmetry assumption. On a circle $G=2k^4/9$ and on the lemniscate $G=0$.

The [Lean statements](../../SolitonClassification/BernoulliAllCubic.lean) are `global_cubic_alternatives` and `global_cubic_excursions` in the namespace `ClosedSimilarity.ClosedUnitFrenetCurve`. The [audit](GlobalCubicComparisonVerification.json) covers the geometric reduction and the comparison below. These results classify a sign-defined class. The classification when both signs occur is open.

## The arc to be tested

The case $G\le0$ is the [returning-arc comparison](BernoulliComparison.md). Suppose now $G\ge0$ and curvature is nonconstant. This implies $kF\ge0$. By [the aligned-inflection theorem](../LowBending/AlignedTurning.md) the angular coefficient vanishes. Translate the dilation center to the origin. With dilation coefficient $a>0$ write

$$
 P=X\cdot N,\qquad Q=X\cdot T,\qquad
 F=-aP,\qquad P_s=-kQ,\qquad Q_s=1+kP.
$$

There is an arc of nonnegative curvature between visits to the center, beginning at $s=l$ with $k(l)=P(l)=Q(l)=0$ and $k_s(l)>0$. The [reverse comparison](BernoulliReverse.md) and [arc extraction](../../SolitonClassification/ArcGeometry.lean) let us stop this arc at the first time $r$ it turns through $3\pi/2$. Here are the relevant details. Set $v=k_s$, $x=2\theta/3$ with $\theta_s=k$ and $\theta(l)=0$, and $d=F-5k^3/18$. On a nonnegative leaf $d\ge0$ by continuity, including at a possible isolated tangency of $k$ to zero. The derivative of

$$
                J=v\sin x-\tfrac13 k^2\cos x
$$

is $d\sin x$. Therefore $J\ge0$ up to $x=\pi$, and $k/\sqrt{\sin x}$ is nondecreasing on the interior up to that turn. It starts strictly positive. This precludes an interior zero or the end of the leaf before $x=\pi$. Thus $k>0$ on $(l,r)$ and $x$ runs from $0$ to $\pi$.

## Two short comparisons

Define

$$
 z=aQ-\tfrac56kv,\qquad
 y=a-\tfrac56(v^2+k^4/9),\qquad w=y+\tfrac53 k d .
$$

Differentiation gives

$$
 d_s=kz,\qquad z_s=y-\tfrac{11}6 k d=w-\tfrac72 k d,\qquad
 y_s=-\tfrac53 v d,\qquad w_s=\tfrac53 k^2z.
$$

**First, $w\ge0$ while $x\le 3\pi/4$.** Otherwise take a negative minimum up to such a point, attained at $t$. Then $z(t)\le0$ by the left derivative of $w$, or because $z(l)=0$. As long as $w<0$, the equation for $z$ forces it to decrease, so $w$ cannot return to zero. Set $\phi=2(x-x(t))$. Up to $\phi=\pi/2$,

$$
 \left(z\cos\phi+\tfrac43 d\sin\phi\right)_s
             =\left(w-\tfrac{31}{18}kd\right)\cos\phi .
$$

The expression strictly decreases from a nonpositive value to a nonnegative one, an impossibility. [Tail comparison](../../SolitonClassification/TailComparison.lean)

**Second, a polynomial test forces $d$ to vanish on an initial subarc.** Stop at $x_*=\arccos(-2/3)<3\pi/4$. With $u=\cos x$ set

$$
 h=(3u+2)^2(5-2u+u^2),\quad g=h\sin x,\quad
 B=\tfrac32(\tfrac12 h\cos x-g'),\quad C=g''-(\tfrac12 h\cos x)' .
$$

Here primes denote $x$ derivatives of the test functions only. Form the boundary expression

$$
       \Phi=\frac94 h\sin x\,\frac yk+Bz+Cd .
$$

The [differentiation identity](../../SolitonClassification/BernAdjFlux.lean) in arclength is

$$
 \Phi_s=-\frac{k}{24}\mathcal R(u)d-\frac94\,h w\,\frac{J}{k^2},
 \qquad
 \mathcal R(u)=360+56u+5400u^2-10143u^3-4170u^4+13797u^5 .
$$

The weight has been chosen to make $\mathcal R>0$ on $[-2/3,1]$. On $[-2/3,0]$ group the last four terms as $u^2(5400-4170u^2)+(-u)^3(10143-13797u^2)$. On $[0,1/2]$ use $5400\ge10143u$ and $360>4170u^4$. On $[1/2,1]$, putting $q=2u-1$, the coefficients of $32\mathcal R$ in ascending powers of $q$ are $20501,1205,9414,64038,60645,13797$. [Polynomial proof](../../SolitonClassification/BernAdjWeight.lean)

At $l$ we have $d=z=0$, and $\sin x/k\to0$ because $x_s(l)=0$ and $k_s(l)>0$. Hence $\Phi$ extends continuously with value zero. At $x_*$ the double root gives $h=B=0$ and $C\ge0$, so $\Phi\ge0$. Yet $\Phi_s\le0$ throughout, strictly wherever $d>0$. It follows that $d=0$ on the open test interval, then $z=0$ and $y=0$ by their differential equations. Continuity gives $y(l)=0$. [Endpoint argument](../../SolitonClassification/ArcEndpoint.lean) · [Vanishing lemma](../../SolitonClassification/ArcZero.lean)

Consequently $k_s(l)^2=6a/5$. The [centered uniqueness theorem](../../SolitonClassification/CenteredBernoulliMarker.lean) propagates the Bernoulli law on the entire curve. The [global geometric theorem](../../SolitonClassification/BernoulliAllCubic.lean) identifies the covering and removes the choice of center. This excludes the long-leaf possibility left by the earlier reverse comparison.
