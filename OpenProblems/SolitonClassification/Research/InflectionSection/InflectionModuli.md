# A common inflection section for all closed expanding profiles

Normalize dilation to one and place the similarity center at the origin.
Consider noncircular immersed profiles. Up to reflection of the plane, every
such closed profile has nonnegative angular rate $b$ and contains a phase
where $k=0$ and $k'>0$. Thus a single transverse section meets every orbit
in question, including profiles with other, multiple inflections.

At such a phase four numbers determine the complete marked trajectory,

$$
(V,F,J,U)=(k',k'',k''',k^{(4)}).
$$

In fact the entire section, including nonreturning trajectories, is the
half-space $V>0$ in these coordinates. The normalized equations give

$$
b=-J,\qquad H=U/V,\qquad
p=\frac{-F-bH}{1+b^2},\qquad q=\frac{-bF+H}{1+b^2}.
$$

Here $p=X\cdot N$, $q=X\cdot T$, and the initial state is $(0,V,p,q)$.
These formulas and the global, unique physical flow give a two-sided
inverse to the map taking initial data to their marked derivatives.
The condition $J\le0$ picks the representatives with $b\ge0$.
[Realization and uniqueness in Lean](../../SolitonClassification/InflectionReturnCoordinates.lean)

## Why the increasing section meets every noncircular orbit

A noncircular periodic support has curvature of both signs. At every
inflection its third curvature derivative is $-b$. If the first three
derivatives and the curvature all vanish, uniqueness forces a straight-line
trajectory, which cannot have changing curvature. Thus a crossing where
$k'=0$ must be cubic; at $b>0$ every cubic crossing is decreasing. At
$b=0$ there are no cubic crossings. Since a sign-changing periodic
function has at least one increasing crossing, an increasing crossing must
be simple. Analyticity of physical curvature ensures the zeros on a compact
period are isolated. The kernel proof uses one-sided Taylor estimates and
continuous induction, and also gives the decreasing section for $b\le0$.
[Transversality theorem](../../SolitonClassification/OrientedInflectionSection.lean)

The phase freedom can be removed even when several increasing inflections
occur. Among all zeros over a period first maximize $V=k'$, then $p$ among
those maximizing $V$, and finally $q$ among the remaining marks. Continuity
and compactness give each maximum, and the first one is strictly positive.
Every maximizer has the same four-state vector. Consequently the choice is
independent of the origin of arclength and of the number of traversals.
[Canonical state and uniqueness](../../SolitonClassification/CanonicalInflection.lean)

## A bounded search for inequivalent shapes

Let $E=\frac12\int k^2\,ds$ and $L$ be the length of the same traversal.
For each finite $K$, the primitive, noncircular similarity classes with
$EL\le K$ have a bounded globally subanalytic set of canonical data in
$\mathbb R^4$, with one point for each shape. We identify translations,
orthogonal transformations of the plane, scale, change of orientation or
origin of arclength and repeated traversals. Here “globally subanalytic”
means definable using restricted real-analytic functions, Boolean
operations and projections. In particular the following alternatives hold.

* In a fixed cap there are finitely many shapes, or an open interval
  parametrizes a real-analytic family of pairwise inequivalent primitive
  closed expanders within that cap. The family may have constant pitch.
* At fixed absolute pitch and within a fixed cap, the number of inequivalent
  shapes is either bounded by a common finite number $N_K$, independent of
  the chosen pitch, or the fiber contains a real-analytic family of
  pairwise inequivalent shapes at that same pitch. Only the finite fibers
  are subject to $N_K$.
* Over all energy levels, a countable collection of distinct shapes entails
  finitely many in every finite cap. An infinite collection in one cap
  already has the cardinality of the continuum.

The previously proved finite-union theorem for the *values of the pitch*
does not distinguish two shapes at the same pitch. The argument here
passes to representatives of the shapes themselves.
[Energy-cap compactness and the pitch spectrum](../../Pitch/EnergyCappedPitchSpectrum.txt)

**Proof.** That compactness theorem bounds $b$, the complete four-state
trace and $L$ for every marked closed solution under the cap. It gives a
positive lower bound on $L$ and excludes limits on either equilibrium
circle. Use the compact subset with $b\ge0$. There is also
$\delta_K>0$ such that each curve in this subset has an increasing
inflection of slope at least $\delta_K$. Indeed start from any limiting
periodic data. The section theorem gives a zero with strictly positive
slope on its periodic extension. Continuous dependence in $C^1$ and
the implicit function theorem continue this zero with at least half its
strictly positive slope for all nearby data. The periodic extension allows
the zero to cross the ends of the chosen period. A finite subcover proves
the assertion whenever the set is nonempty.

Let $\Phi_b^t$ denote the joint real-analytic flow on the support state,
and adjoin the equations $\theta'=k$, $B'=k^2$ with zero initial values.
The real flow exists for all time. Over compact boxes of the initial
state, $b$ and $t$, its coordinates and the two integrals are restricted
analytic after a finite subdivision and affine reparametrization. At a
mark $d=(V,F,J,U)$ use the rational formulas above to set $b(d),z(d)$.
The range of $d$ is bounded on the cap since $J=-b$ and
$U=V(q-bp)$; on maximizing marks its first coordinate stays above
$\delta_K$. The relation between $d$ and a full closing length $L$ is
globally subanalytic by the equations and inequalities

$$
\Phi_{b(d)}^L z(d)=z(d),\qquad
\theta(L)=2\pi m,\qquad L B(L)\le 2K .
$$

Only finitely many integers are needed, since $(2\pi m)^2\le 2K$.
These conditions reconstruct an actual closed immersion. Conversely they
hold for every marked candidate under the cap. A reconstructed nonconstant
periodic curve has a least positive geometric period: its position periods
form a closed proper subgroup of the real line. Passing to that period
decreases $EL$. Select the least admissible positive $L$ by requiring that
no shorter admissible closing time exist. This is a definable condition, as
is the lexicographic maximality of $(V,p,q)$ among zeros of $k$ throughout
$[0,L]$. All comparison times lie in one bounded interval.

For oriented curves with oriented plane this selects a unique state and
pitch. For the remaining finite symmetries, reversal of arclength acts
on the state by $(k,v,p,q)\mapsto(-k,v,-p,-q)$ with time reversal and
leaves $b$ fixed. Plane reflection acts by
$(k,v,p,q,b)\mapsto(-k,-v,-p,q,-b)$. Take the lexicographically largest
of the canonical four derivative tuples for these choices with $b\ge0$.
Finitely many comparisons preserve definability. Two equal representatives
give the same complete support by the reconstruction formulas, and then
the same plane curve up to its initial tangent orientation. Conversely any
similarity between noncircles induces one of the stated comparisons:
normalized scale is fixed by the positive dilation, and the rates and
center relative to the frame are unique on any nonconstant curvature arc.
[Parameter and center uniqueness](../LocalParameterRigidity/LocalParameterRigidity.md)

The resulting canonical set, and its graph with the least length, are
bounded globally subanalytic sets. An infinite globally subanalytic set
contains a positive-dimensional real-analytic stratum. Apply this to the
graph of the least length: its projection onto the four derivative tuples
is injective. A small analytic arc in one such stratum therefore has
distinct tuples, and the reconstructed positions vary analytically after
rescaling the parameter to one period. The same reasoning applies in a
fixed-pitch fiber. Uniform finiteness of the finite fibers follows from
cell decomposition applied to the definable projection onto the pitch.
Finally the positive integer energy caps exhaust every closed shape.
[Bierstone and Milman, subanalytic geometry](https://www.numdam.org/articles/10.1007/BF02699126/) ·
[van den Dries and Miller, §§4.2–4.5](https://people.math.osu.edu/miller.1987/newg.pdf)

## Certifying transversality over a whole cap

For rational $K>0$ a positive rational $\delta_K$ can also be found by a
terminating subdivision procedure. This observation gives a way to turn
coverage of the section into a finite certificate. No enumeration of the
individual periodic solutions is required to find this bound.

Use normalized primitive traversals. The identity $L^2\le\sqrt2K$ bounds
their lengths. Set $A=1+L_{\max}$ with a rational upper bound
$L_{\max}>2^{1/4}\sqrt K$. The explicit estimates from the crossing-count
proof give $L>2^{-11}$, $|k|\le2^{11}A$, $|k'|\le2^{33}A^4$,
$|b|\le2^9A^2$, and $|p|,|q|\le2^{20}A^2$. Take the closed rectangular
box in $(z,b,L)$ obtained from these bounds with $0\le b\le2^9A^2$.
The shooting equations can admit additional solutions in this box;
covering the whole box remains sufficient.
[Explicit phase and time bounds](../CrossingComplexity/CrossingComplexity.md)

Subdivide rational boxes and dovetail validated ODE evaluations of the
following three open tests.

1. Some component of $\Phi_b^L z-z$ is strictly nonzero, or the terminal
   frame differs from the initial one, as witnessed by
   $\sin\theta(L)\ne0$ or $\cos\theta(L)\ne1$.
2. On $[0,L_{\max}]$ the curvature has one strict sign. Any exact return
   with this property is a circle by one-sign rigidity. Both equilibrium
   circles satisfy this open test.
3. For some rational $s_-<s_+$ and $\eta>0$, the curvature is negative at
   $s_-$, positive at $s_+$, and $k'>\eta$ throughout that interval.
   It suffices to enumerate windows inside $(-1,L_{\max}+1)$, since the
   curve may be extended across either end of its period.

At each real point of the parameter box at least one test holds. Failed
returns give the first test. Closed noncircles give the third by the simple
inflection theorem and continuity. For polynomial ordinary differential
equations these strict tests persist on parameter neighborhoods and are
verifiable there with rational interval bounds. One explicit convergence
argument is to use a rational Euler polygon through a proposed rational
initial value, enclose its differential residual on every mesh interval,
and bound the Lipschitz constant of the polynomial field on a rational
tube around it. Gronwall's inequality bounds the difference from all
true solutions with initial values and parameters in the box, treating
the parameters as extra constant states. For each fixed true solution
on the finite test interval the solution has a compact trace, the local
Lipschitz bound is finite, and polygon residual and initial error can be
made arbitrarily small. Interval bounds for sine and cosine can be
obtained by their Taylor series. Enumerating rational data with arbitrarily
fine meshes thus finds witnesses for sufficiently small parameter boxes.

Compactness gives finitely many such witnesses covering the original
box. Enumerate until the verified boxes cover it, a rational box-union
test. The minimum of their positive crossing slopes from test 3 is a
valid $\delta_K$. If that test contributes no boxes, the cap contains
no noncircular solutions. With an explicit bound $M_2$ on $|k''|$
from the support equation and the phase bounds, successive crossings
with $k'\ge\delta_K$ are separated by at least $2\delta_K/M_2$:
Rolle's theorem gives a zero of $k'$ in between, and the two endpoint
slopes each need at least $\delta_K/M_2$ arclength to reach it.

At each marked return the time derivative of the first return equation
$k(L)=0$ equals $k'(L)=V\ge\delta_K$. The implicit function theorem
therefore eliminates $L$ near that root. The remaining local equations
in four unknowns $(b,V,p,q)$ require that $V,p,q$ return to their initial
values and that the accumulated turning equal $2\pi m$. Any analytic
family of distinct shapes in one cap produces a nonconstant analytic arc
of zeros of these four equations on one chart. Along a subarc its tangent
is nonzero, so their four-by-four Jacobian is singular. If all such
roots in the cap are regular, there are finitely many inequivalent shapes
there. Singular isolated roots are also possible; the Jacobian test is
sufficient for isolation.

No numerical $\delta_K$ or uniform-fiber bound $N_K$ has been evaluated here.
The Lean modules establish section coverage, realization, uniqueness and
the canonical mark. The compact-moduli alternatives use the written
compactness and subanalytic arguments above. Deciding whether there exists
an analytic family of inequivalent closed curves in a single cap, or
determining the actual canonical return tuples, would further narrow this
classification.
