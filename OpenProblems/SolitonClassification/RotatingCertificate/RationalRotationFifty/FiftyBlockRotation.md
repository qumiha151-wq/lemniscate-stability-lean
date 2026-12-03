# A primitive rotating elastic expander with turning number 51

There is a noncircular closed planar free-elastic expander with normalized
dilation one, pitch between 0.0447 and 0.0448, and absolute primitive
turning number 51. Its least geometric period consists of 50 least
curvature-support periods. One support period rotates the curve about its
similarity centre through −51/50 turns. The Euclidean symmetry group of
the image is cyclic of order 50. The normalized pitch starts
0.044770427758581906803850205993. Both directions of traversal describe
the same image.

There is a neighborhood of this positive pitch and this oriented support
orbit in which all complete, confined closed orbits can be described.
They correspond to the rational values of the turning per support period.
The support fixed point has two contracting transverse multipliers and
one expanding multiplier. The previously verified negative-turn orbits at
pitch near 0.009687 and 0.106444 each have one contracting multiplier and
two expanding multipliers. A continuous family of marked support orbits
with continuous positive return times joining either of those primitive
returns to the present primitive return must encounter a transverse
multiplier equal to $+1$.
Whether these orbits belong to a continuous joining family is open.
[Earlier small-pitch pencil](../../SolitonClassification/Rotating/FloquetPencil.lean)
· [Earlier integer-angle pencil](../../SolitonClassification/Rotating/IntegerWindingPencil.lean)

## Validated support return

Write $p=X\cdot N, q=X\cdot T, T'=kN, N=JT, u=k'/8$.
The augmented vector field in the coordinates $(k,u,p,q,b,\theta)$ is

$$
(8u,-k^3/16-p/8-bq/8,-kq,1+kp,0,k).
$$

Freeze $e=-0.05995393111634394$ and $g=-0.9982011451324311$.
The shooting parameters are $c=(k_0,p_0,l,\alpha,b)$, the initial
state is $z=(k_0,\alpha e/8,p_0,\alpha g,b,0)$, and
$Q(k,u,p,q,b,\theta)=(k,8u,p,q,\theta)$.
For a target number of turns $h$, the five equations are

$$
G_h(c)=Q(\Phi(l,z)-\Phi(-l,z))-(0,0,0,0,2\pi h)=0 .
$$

Take the exact decimal centre in [frozen.json](frozen.json), whose
half-time is approximately 29.66078992069. Both half trajectories and
their six-by-six fundamental matrices are computed with degree-60
Taylor polynomials on 4000 steps at 85 decimal digits. The formulas and
proof of the majorants, accumulated reset errors, variation estimates,
moving-endpoint Hessian bound and contraction are given in [the
integer-angle proof](../IntegerWinding/IntegerRotatingWinding.md).
They apply to any centre satisfying the inequalities checked here.
In particular the outer bounds for $k,u,p,q,b$ are $9,5,9,9,0.2$.
For each signed grid the replay tests the actual maximum of each
coordinate plus its speed bound times one step against the outer bound,
with margin greater than 0.05 for the four moving coordinates. It also
tests both fundamental norms times the local Grönwall factor against
20000. The derivative, Hessian and speed bounds are 18, 4 and 90.
Bounding the cubic Taylor majorant by $90(1+w/10)^3$ gives the scalar
solution $10((1-18t)^{-1/2}-1)$. Varying the initial condition gives
the matrix majorant $(1-18t)^{-3/2}$. The grid checker includes the
analytic tails and the ball rounding errors before each midpoint reset.
[Positive grid](plus.json) · [Negative grid](minus.json) · [Grid routine](trajectory.py)

Use the infinity radius $r=10^{-30}$ in parameter space. For the
central angle $h_0=-51/50$, let $B$ be the computed dyadic inverse
preconditioner, $\eta$ bound $\|BG_{h_0}(c_0)\|_\infty$, and
$q_*$ bound $\|I-BDG(c)\|_\infty$ throughout the cube.
Changing $h$ adds a constant to the last residual. The checker proves

$$
q_*<0.01,\qquad \eta+2\pi\|B\|_\infty 10^{-37}+q_*r<r .
$$

There is therefore a unique root in the cube for every
$|h-h_0|\le10^{-37}$, analytic on its interior by the analytic
implicit function theorem. Each root lies within
$(\eta+2\pi\|B\|_\infty 10^{-37})/(1-q_*)$ of the centre. An
entrywise enclosure of the shooting Jacobian on that smaller ball
gives $db/dh=2\pi(DG)^{-1}_{55}$ between
$4.3725916568-5.51\cdot10^{-11}$ and
$4.3725916568+5.51\cdot10^{-11}$ throughout. The central root is
within $2.52\cdot10^{-36}$ of the frozen decimal centre in the
infinity norm. [Enclosures and residual bounds](certificate.json)
Thus the pitches of the rational-angle closures form a countably
infinite dense subset of a nontrivial pitch interval wholly inside
$(0.0447,0.0448)$. Their pitch magnitudes distinguish their
similarity classes because a noncircular closed soliton determines
its normalized pitch magnitude.
[Root and derivative checks](verify.py)

## Primitive period and local classification

The computed bound $k''(0)<-200$ proves that the support is
nonconstant. A nonconstant periodic trajectory of an $L$-Lipschitz
autonomous field on a convex set has period at least $4/L$. Indeed
at a point of maximum speed $M$, subtract the mean of its periodic
derivative. The Lipschitz bound and the two directions around the
circle give
$M\le (LM/T)\int_0^T\min(t,T-t)\,dt=LMT/4$.
If $2l$ repeats a shorter support period, it has a prime divisor
$d<300$ with a support return at $2l/d$. For every prime up to 300
the grid locates the nearest node to $2l_0/d$, compares its state to
the initial state, and subtracts the two state errors and the
componentwise derivative bounds times the timing error. The strictly
positive differences in the positive grid exclude each such return.
The inequalities hold over the whole closed parameter cube.

For any root, return of the four support coordinates extends periodically
by uniqueness. Reconstruction $X=qT+pN$ gives $X'=T$, and
$k''+k^3/2=-p-bq$ gives the normalized profile equation. On each
support return the frame, and hence the whole reconstructed profile,
rotates by $2\pi h$. Conversely any period of the physical curve is
a period of its support and its frame. A reduced rational $h=m/d$
therefore has primitive physical period $2ld$, with signed turning
$m$. Irrational $h$ does not close. At the central root the
reconstructed period is $100l$, and signed turning is −51.

In physical time the corresponding evolving image is
$(1+4t)^{1/4}R_{(b/4)\log(1+4t)}X$, for $t>-1/4$.
Indeed $\lambda'=\lambda^{-3}$ for $\lambda=(1+4t)^{1/4}$
and the angular velocity is $b\lambda^{-4}$, giving normal
velocity $-\lambda^{-3}(k''+k^3/2)$ on the transformed profile.

To identify the image symmetries, a Euclidean isometry carrying this
image to itself agrees on an open analytic arc with the original
unit-speed immersion after a shift or a reversal of arclength. Indeed,
compactness supplies a finite covering of the image by compact embedded
analytic parameter arcs. At least one of these arcs contains a subarc
of the transformed parametrization, by the Baire theorem applied to a
closed interval in its parameter. On that subarc the original arc has
an analytic local inverse, and unit speed forces the resulting change
of arclength to have constant derivative $+1$ or $-1$. Analytic
continuation then gives the agreement for all arclengths. Reflection
of the plane changes $b$ to $-b$ while reversing the traversal preserves
the pitch. The uniqueness of rates and of the centre on a noncircular
curve consequently excludes every reflection and makes every
orientation-preserving isometry fix the centre. Such an isometry
preserves the traversal orientation since reversing it would change
the nonzero total signed turning. It therefore acts by a shift, which
preserves $p,q,k,u$ and hence is an integer multiple of the primitive
support period. These shifts give exactly the fifty powers of the
one-block rotation. [Rate uniqueness](../../Research/LocalParameterRigidity/LocalParameterRigidity.md)

Write $M_\pm$ for the true fixed-time, fixed-pitch support derivative
blocks at the two endpoints. The based return derivative is
$M_+M_-^{-1}$. The grid errors and the bound on root displacement give
intervals for all entries of both blocks uniformly over the angle window.
The determinant of $M_+-zM_-$ has opposite signs at each pair

$$
(-2000,-1000),\qquad(-1/50,-1/100),\qquad(3/100,1/20).
$$

The fourth root is exactly one, since the nonvanishing velocity of the
periodic support is fixed by the return. The support flow derivative is
invertible by uniqueness of the time-reversed flow, so the pencil has
degree four, and these are all its roots with multiplicity one.
There are precisely two transverse stable directions. The Lean theorem
proves the three real root intervals for every pair of matrices in
the rational endpoint boxes. The replay checks that the true matrices
lie in these boxes. [Multiplier intervals](hyperbolic.json)
· [Lean theorem](../../SolitonClassification/RationalRotationFiftyPencil.lean)

For the present three-dimensional transverse return derivative $A$,
all three factors $1-\lambda_j$ are positive, so $\det(I-A)>0$.
Each of the two earlier primitive returns has two negative transverse
multipliers and one positive multiplier strictly greater than one,
so $\det(I-A)<0$ there. Along a continuous marked family the derivative
on the quotient by the nonzero flow direction, and consequently its
characteristic polynomial, vary continuously. A zero of $\det(I-A)$
is required on any joining path. The full return derivative there
has the eigenvalue one with algebraic multiplicity at least two.

At the central orbit take a transverse section. The return fixed point
varies analytically with pitch because all transverse multipliers miss
one. It is locally the only complete orbit confined near this support
cycle, even for unrestricted periods. To see this, use stable and
unstable coordinates in which the stable derivative and inverse
unstable derivative have norm at most $\rho<1$. After subtracting
the nearby fixed point and choosing a small ball, the nonlinear
remainder has Lipschitz constant $\xi<1-\rho$, uniformly in pitch.
Iterating to the past in the stable equation and to the future in
the unstable equation bounds the supremum $S$ of any confined
bi-infinite section orbit by $\xi S/(1-\rho)$, hence $S=0$.
A tubular phase advances strictly along the primitive cycle, so
shrinking the tube ensures that all complete confined orbits have
such a bi-infinite section orbit. Since $b'(h)\ne0$, the shooting
family parametrizes this continuation over a pitch neighborhood.
Inside the stated angle window every different reduced rational
$h=-m/d$ has $|h+51/50|\ge1/(50d)$, so $d\ge 2\cdot10^{35}$.
Also $m>d$. Thus the central curve is the sole primitive closed
profile of absolute turning at most $2\cdot10^{35}$ in a suitable
tube and pitch neighborhood. More generally, at these turning numbers
every confined closed curve is a multiple cover of the central one.
With $E=\tfrac12\int k^2\,ds$, Cauchy–Schwarz gives
$EL\ge2\pi^2m^2$. Every other primitive closed profile in this
neighborhood consequently has $EL>8\pi^2\,10^{70}$.
[Lean rational gap](../../SolitonClassification/RationalRotationFiftyGap.lean)

Each of the infinitely many primitive rational profiles in a smaller
open angle interval is an isolated point of the full smooth moduli
space of noncircular closed soliton immersions up to similarity and
arclength phase and orientation. Give a closed immersion the smooth
topology on constant-speed parametrizations with domain the unit
circle. Near any one reference immersion, its signed turning number
is constant by regular homotopy. The two similarity rates depend
continuously on the curvature jets: at some regular phase a nonzero
rate minor recovers both rates, and the nonzero minor persists.
The support components at that phase follow continuously from the
stress equations, so the centre and the dilation-one normalization
are continuous there as well. Thus nearby actual solitons have their
normalized supports and pitch in the isolating tube. Fixed total
turning bounds the reduced numerator even for a multiple cover,
leaving only finitely many fractions in a compact angle interval
bounded away from zero. Shrinking around the reference fraction
excludes the others, and its turning number fixes the covering
multiplicity. The return family then gives a single shape. Every sequence of distinct such rational shapes
leaves every finite energy-length cap, by the same turning bound and
the finiteness of fractions with bounded numerator in the angle interval.

## Counting shapes below an energy-length cap

Let $I$ be the full certified turn interval, or any closed subinterval
of positive length. Write $S(h)=2l(h)$ for the primitive support period,
$E_s(h)=\frac12\int_0^{S(h)} k_h(s)^2\,ds$, and $W(h)=S(h)E_s(h)$.
These functions vary analytically on a neighborhood of $I$, by the
analytic shooting equations and strict contraction inequalities. For
$h=-m/d$ in lowest terms the primitive closed expander has $EL=d^2W(h)$.
Let $N_I(K)$ count the distinct primitive similarity classes from this
family with $h\in I$ and $EL\le K$. The positive pitch derivative makes
each rational count exactly once. As $K\to\infty$,

$$
N_I(K)=\frac{3K}{\pi^2}\int_I \frac{dh}{W(h)}
            +O_I(\sqrt K\log K).
$$

Indeed, use planar coordinates $(u,v)=(d,m)/\sqrt K$ in the region
$u>0$, $h=-v/u\in I$, $u^2W(h)\le1$. Its area is
$\tfrac12\int_I W(h)^{-1}\,dh$, using the Jacobian $u$ in coordinates
$(u,h)$. Its boundary consists of two segments and an analytic compact
arc, since $W(h)\ge2\pi^2h^2>0$ by Cauchy–Schwarz. In a dilation of
factor $t$ the number of nonzero lattice points is the area times
$t^2$ plus $O_I(t+1)$, by covering the boundary with unit squares.
For instance partition the boundary into arcs of length at most one,
each meeting a bounded number of such squares. To count primitive
points apply $\sum_{n\mid\gcd(m,d)}\mu(n)$ and sum the lattice estimate
at $t/n$ for $n\le C_I t$. The main coefficient is
$\sum_{n\ge1}\mu(n)n^{-2}=1/\zeta(2)=6/\pi^2$, with tail $O_I(1/t)$.
The remaining errors sum to $O_I(t\log t)$. Taking $t=\sqrt K$ gives
the formula. For comparison, the primitive lattice-point density and
Möbius inversion are treated for rational polygons in [Bárány, Martin,
Naslund and Robins](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/primitive-points-in-rational-polygons/4676795EFB835B1B1CF0960CF6582F4C).

Throughout the certified interval, $S<60$ and $|k|\le9$, giving
$W\le81\cdot60^2/2=145800$. For the full interval of width
$2\cdot10^{-37}$ this implies

$$
\lim_{K\to\infty}\frac{N_I(K)}K
\ \ge\ \frac{6\cdot10^{-37}}{145800\pi^2}>0 .
$$

Thus this single varying-pitch family supplies a linear lower bound
for the global number of inequivalent primitive rotating closed
expanders below an energy-length cap, even when other families cross
the same range of pitches. The coefficient above counts this family.

## Reproduction

From this directory run `python replay.py` using Python 3.12 and
`python-flint==0.9.0`. The two grids are recomputed in a temporary
directory. `python replay.py --saved` uses the archived grid reports
and repeats the root, primitive-period, pitch-variation, multiplier
and Lean-box tests. Both modes require ordinary enabled Python
assertions. Build the classification project's `SolitonClassification.AxiomAudit`
target to check the Lean component.
