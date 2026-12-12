# A shape comparison with Bernoulli's lemniscate

Write $k$ for signed curvature of a smooth immersed plane curve parametrized by arclength $s$, and $F=k''+k^3/2$ for the elastic force. A prime denotes an arclength derivative unless specified otherwise.

**Rigidity theorem.** A closed similarity solution of free elastic flow satisfies

$$
            kF\ \le\ \frac{5}{18} k^4\qquad\text{everywhere}
$$

if and only if it is a Bernoulli lemniscate, with any positive integer covering multiplicity. Its similarity is a pure dilation about its double point. There is no bound on the energy, turning, number of inflections, embeddedness of a leaf, symmetry or rotation coefficient. In particular every other closed similarity solution has an open arc of strict reverse inequality.

The forward implication is formalized from the physical generator with arbitrary translation, dilation and rotation coefficients through the explicit global parametrization and positive integer multiplicity. The converse is the elementary substitution at the end of this note. The comparison uses no parameter sweep or numerical certificate.

## A comparison for arbitrary returning arcs

Suppose $l<r$, $k(l)=k(r)=0$ and $k>0$ on $(l,r)$. Assume

$$
            k''+\frac29 k^3\le 0.
$$

The only geometric hypothesis we need is that the displacement projected on the halfway tangent vanishes. This holds, in particular, if $X(r)=X(l)$. Under these conditions the total turn is $3\pi/2$ and the differential inequality is an equality everywhere.

Let $\theta' = k$, $\theta(l)=0$ and $\theta(r)=2b$. Set

$$
 W=k'\sin(2\theta/3)-\tfrac13 k^2\cos(2\theta/3).
$$

Then $W(l)=0$ and $W'=(k''+2k^3/9)\sin(2\theta/3)$. Up to turn $3\pi/2$ this function is nonincreasing. If the turn reaches $3\pi/2$ in the interior, $W$ there equals $k^2/3>0$, which is impossible. Hence $b\le 3\pi/4$. Equality gives $W(r)=0$ so $W$ is identically zero. The positive sine in the interior then gives the asserted differential equation.

It remains to rule out $b<3\pi/4$. Let $m$ be the unique point with $\theta(m)=b$ and write $x$ for the projection on $T(m)$. Then $x'=\cos(b-\theta)$. We prove $x(m)>x(l)$. This is immediate for $b\le \pi/2$. Otherwise choose $c\in(l,m)$ with $\theta(c)=b-\pi/2$. In the open half arc use

$$
 R=\frac{k}{\sqrt{\sin(2\theta/3)}},\qquad
 G=3\sqrt{\sin(2\theta/3)}\cos(b-\theta/3).
$$

Direct differentiation gives

$$
 R'=\frac{W}{\sin^{3/2}(2\theta/3)}\le 0,\qquad
 G'=R\cos(b-\theta).
$$

Consequently $(R(c)x-G)'=(R(c)-R)\cos(b-\theta)\ge0$ on both sides of $c$. Only $G$ is needed at the endpoints, where it is continuous. Since $G(l)=0$ and $G(m)=3\sqrt{\sin(2b/3)}\cos(2b/3)>0$, we have $x(m)>x(l)$. Applying the same argument to $-x(-s)$ with curvature $k(-s)$ and angle $2b-\theta(-s)$ yields $x(r)>x(m)$. This contradicts vanishing projected displacement. The argument uses no singular endpoint integration.

## From a general similarity to a returning arc

Center the similarity at the origin. With $N=JT$, $P=X\cdot N$, $Q=X\cdot T$, the equations are

$$
 F=-aP-bQ,\qquad P'=-kQ,\qquad Q'=1+kP
$$

with dilation $a>0$ and angular speed $b$. Here $b$ denotes the speed, independently of the half-angle above. By the hypothesis $k(k''+2k^3/9)\le0$. On every component where $k>0$ it is strictly concave and where $k<0$ it is strictly convex. It cannot have a single strict sign throughout a period by periodicity. Nor can it be identically zero on a closed immersion. Pick a nonempty strict-sign component, changing the orientation of the parameter if needed to obtain positive curvature there. Its endpoints are finite by periodicity and each is a zero of $k$. Strict concavity implies $k'(l)>0$ and $k'(r)<0$ by comparison with an interior chord. Thus both are genuine sign crossings.

At either endpoint $t$, continuity and the signs on the two sides force $D=F-5k^3/18$ to vanish. Moreover $k'(t)D'(t)\le0$. But $D'(t)=-b$. The two opposite crossing directions force $b=0$, giving $P(t)=0$. Then $D'(t)=0$. Since $D$ has opposite weak signs on the two sides, $D''(t)=0$, whereas differentiation gives $D''(t)=a k'(t) Q(t)$. Thus $Q(t)=0$, so both endpoints are at the dilation center. The comparison applies and proves $k''=-2k^3/9$ on this entire arc.

## Reconstruction and global uniqueness

Write $V=k'(l)>0$. The oscillator has first integral $(k')^2+k^4/9=V^2$. On the arc $P=-5k^3/(18a)$, and $P'=-kQ$ gives $Q=5kk'/(6a)$. Evaluating $Q'=1+kP$ by continuity at $l$ yields $V^2=6a/5$. The support state at the initial inflection is therefore completely determined by the dilation,

$$
                       (k,k',P,Q)=(0,\sqrt{6a/5},0,0).
$$

To see the geometry directly set $X(l)=0$, $T(l)=1$ and identify the plane with $\mathbb C$. The first integral and oscillator give $k'+ik^2/3=V e^{2i\theta/3}$ by differentiating both sides. Integration of $X'=e^{i\theta}$ gives $X=(k/V)e^{i\theta/3}$. In polar variables $\rho=|X|$, $\phi=\theta/3$ this is $\rho^2=(3/V)\sin(2\phi)$, a Bernoulli leaf. Reflection by a half turn at the endpoint, with arclength reversed, solves the same support system with the same data. Uniqueness extends the curve to the other leaf and then periodically. The positive and negative curvature intervals alternate, so the least period is the two-leaf length and every other period is an integer multiple of it.

Conversely the displayed parametrization, with $V^2=6a/5$, has $F=5k^3/18=-aP$ and satisfies the equality at every point. Its rescalings and covers give the asserted class.

## Lean verification

* [Returning arcs](../../SolitonClassification/BernoulliArcComparison.lean) proves the turn bound, projection inequality and equality case in arclength.
* [Endpoints](../../SolitonClassification/BernoulliArcEndpoints.lean) obtains a strict-sign component, endpoint derivative signs and vanishing angular coefficient. Its proof of vanishing angular coefficient uses the sign of $k^3-F$ at crossings.
* [Center and slope](../../SolitonClassification/BernoulliArcCenter.lean) locates the dilation center and recovers the initial slope from the local cubic law.
* [Physical classification](../../SolitonClassification/BernoulliCubicUpper.lean) proves `ClosedSimilarity.ClosedUnitFrenetCurve.bernoulli_all_generators_of_cubic_upper`. The conclusion includes [the global Bernoulli parametrization](../../SolitonClassification/BernoulliPhysicalCover.lean).
* [Kernel audit](BernoulliComparisonVerification.json) records the checked source and dependency hashes.

Profiles on which $kF>5k^4/18$ somewhere remain outside this comparison class.
