# The reverse cubic inequality and the turn of a leaf

This separate argument concerns the reverse of the [analytic comparison](BernoulliComparison.md). Here $k$ is signed curvature, $F=k''+k^3/2$, and $U=L\int_0^L k^2\,ds$.

**Statement.** Let a smooth closed planar similarity profile satisfy
$$
 kF\ge \frac5{18} k^4 \qquad\text{everywhere}.
$$
It is a circle, a Bernoulli lemniscate, or a pure dilator with a pair of centrally exchanged leaves each of absolute turn greater than $3\pi$. Covers are allowed. In the last case, on a full period,
$$
 \int |k|\,ds>6\pi,\qquad U>36\pi^2 .
$$
In particular a profile with $U\le36\pi^2$ that is neither a circle nor Bernoulli has open arcs of **both** signs of $kF-5k^4/18$. This follows by combining the statement with the forward comparison.

## The nonnegative returning arc

A closed similarity profile whose curvature has a single weak sign is a centered circle by [one-sign rigidity](../RadiusBounds/UniformRadiusGapAllPitches.md). This includes curvature of one strict sign. Suppose henceforth the profile is noncircular. Our inequality implies $kF\ge0$ everywhere. The [aligned-inflection theorem](../LowBending/AlignedTurning.md) proves that the angular rate vanishes and all joint zeros of $k,F$ are simple centered inflections. The positive dilation rate is denoted by $a$. Relative to the dilation center we have $F=-aP$, $P'=-kQ$, $Q'=1+kP$, where $P=X\cdot N$ and $Q=X\cdot T$.

Here are details concerning zeros, including those which are not sign crossings. At a joint zero, $k'\ne0$ by uniqueness of the straight-line solution. At any other curvature zero, $F\ne0$ and $kF\ge0$ force $k$ to keep one weak sign nearby, so $k'=0$ and $k''=F\ne0$. Thus every such zero is exactly quadratic, and all zeros are isolated. No higher-order zero was omitted. There are finitely many on a period by compactness. Since $k$ has both signs, there are adjacent joint zeros $l<r$ with $k'(l)>0$ and $k'(r)<0$ and with $k\ge0$ on $[l,r]$. The center is visited at both ends. The half-turn and arclength reversal about $l$ reflect this arc to $[2l-r,l]$, of opposite signed curvature. The two arcs fit in a period because $r-l\le L/2$: the centered symmetry and periodicity give a further joint zero at $l+L/2$.

Let $\theta(l)=0$, $\theta'=k$, $\theta(r)=2b$. The isolated zeros imply that $\theta$ is strictly increasing. The differential inequality $k''+2k^3/9\ge0$ holds wherever $k>0$, and hence throughout by continuity. In particular it holds at the quadratic contacts.

## A sharp lower turn and a forbidden interval

The same comparison expression
$$
 W=k'\sin(2\theta/3)-\tfrac13 k^2\cos(2\theta/3)
$$
is now nondecreasing from zero until turn $3\pi/2$. An earlier return would give $W(r)<0$ because $k'(r)<0$. If $2b=3\pi/2$, both endpoint values are zero and $W'=0$ implies the Bernoulli oscillator on the open interval. Its first integral makes $k$ strictly positive there. The support reconstruction in the forward theorem determines the complete Bernoulli cover.

Suppose $3\pi/2<2b\le3\pi$, and let $\theta(m)=b$. On $(l,m)$,
$$
 R=\frac{k}{\sqrt{\sin(2\theta/3)}}
$$
is nondecreasing, since $R'=W/\sin^{3/2}(2\theta/3)\ge0$. It is strictly positive near $l$ and consequently on all of $(l,m)$. On $(m,r)$ the same conclusion holds using the reversed angle $2b-\theta$. In particular zeros in the open half arcs need no further treatment.

Let $x$ denote the projection on the halfway tangent $T(m)$, so $x'=\cos(b-\theta)$. The point $c$ defined by $\theta(c)=b-\pi/2$ lies in $(l,m)$. On that open half,
$$
 G=3\sqrt{\sin(2\theta/3)}\cos(b-\theta/3),\qquad
 (R(c)x-G)'=(R(c)-R)\cos(b-\theta)\le0.
$$
For the sign on the first part, use $\pi/2\le b-\theta\le3\pi/2$. Hence
$$
 R(c)(x(m)-x(l))\le 3\sqrt{\sin(2b/3)}\cos(2b/3).
$$
The right hand side is strictly negative if $b<3\pi/2$, and is zero at the endpoint $b=3\pi/2$. Applying the same argument to $-x(-s)$, with the reversed arclength parameter and angle, bounds $x(r)-x(m)$ in exactly the same way. The strict case contradicts $x(r)=x(l)$.

At $b=3\pi/2$, equality of the displacements forces $R(c)x-G$ to be constant throughout $[l,m]$. As $\cos(b-\theta)$ vanishes only at the one interior point $c$, $R$ is constant on $(l,m)$. Thus $k(m)=0$ by continuity of $k=R(c)\sqrt{\sin(2\theta/3)}$. Also $W=0$ there on the open half, so $k''=-2k^3/9$. The first integral $k'^2+k^4/9=k'(l)^2$ now implies $k'(m)\ne0$, which is impossible at an interior zero of a nonnegative function.

This proves the claimed strict gap. The absolute turn bound follows from the two reflected arcs and $U\ge(\int |k|)^2$ by Cauchy–Schwarz.

## Scope

The [physical theorem and both open arcs](../../SolitonClassification/BernoulliCubicLower.lean) are proved in Lean for $U\le36\pi^2$, with arbitrary generator coefficients. The Lean proof uses [the sign test $k+F$](../../SolitonClassification/BernoulliReverseLeaf.lean) to retain every quadratic contact in the chosen arc. It derives [strict turn below $3\pi$](../../SolitonClassification/BernoulliTurnGap.lean) already from the energy bound, a curvature zero and the half-turn symmetry. The energy estimate is strict even at equality in the assumed cap because $L|k|-6\pi$ is nonzero at that curvature zero. The [reverse projection comparison](../../SolitonClassification/BernoulliArcReverse.lean) then suffices on the strict interval. [Kernel audit](BernoulliReverseVerification.json)

The proof excluding the exact $3\pi$ turn without an energy hypothesis is a written extension. The conclusion leaves open the possibility of a reverse-inequality profile with larger turn.
