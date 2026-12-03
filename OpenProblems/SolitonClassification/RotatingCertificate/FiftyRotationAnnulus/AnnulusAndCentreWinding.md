# Centre winding and annular limits of the fifty-block rotating family

The primitive curve of tangent turning number $-51$ winds exactly $-1$
about its similarity centre. Its minimum centre distance lies between
0.373 and 0.378, its maximum between 6.894 and 6.899. The same radial
bounds apply throughout the certified angle window
$I=[-51/50-10^{-37},-51/50+10^{-37}]$ of the [fifty-block family](../RationalRotationFifty/FiftyBlockRotation.md).
The absolute centre winding numbers of the **primitive** closed curves
on this whole family are exactly

$$
\{1\}\ \cup\ \{n\in\mathbb N:n\ge 4\cdot 10^{33}\}.
$$

The base curve is the only primitive profile in this window with centre
winding of absolute value one. Distinct high-denominator closed curves
whose angles tend to the base angle converge as plane images to an entire
annulus with a centre hole, while the base immersion is isolated in
the smooth topology on closed solitons. The annular limit holds at
every rational or irrational target angle in the window.

## Distances and degree of the support loop

Use the previously validated arclength equation
$X=e^{i\theta}(q+ip)$, $X'=e^{i\theta}$ and $\theta'=k$.
Put $Z=q+ip$. At each of the 4001 nodes on each signed half-block, the
previous shadowing and moving-time estimates bound the difference
between each physical coordinate and its frozen-centre reset value by
$10^{-18}$. Here a node with fractional time $j/4000$ is compared with
the same fraction of the **actual** half-period. This bound holds for
every root in the certified shooting cube.

The radial replay inflates $p,q$ by those errors, then takes their
Euclidean norm. The radius $|Z|=|X|$ is 1-Lipschitz in arclength
since $X$ has unit speed. Every point lies within half a mesh step
of a node and this distance is less than 0.00371. Applying this
bound in both directions and using the actual positive-half extrema
gives, for the true minimum $a(h)$ and maximum $b(h)$ over a block,

$$
0.373<a(h)<0.378,\qquad 6.894<b(h)<6.899.
$$

Write the argument increment between successive nodes as the arctangent
of their planar cross product divided by their dot product. The grid
verifies every dot product is positive. The identity $Z'=1-ikZ$ bounds
the speed of the true argument by $9+1/0.373$. Over one mesh cell this
is less than a quarter turn, so the principal increments give the true
lifted argument change on every cell. The sum over the positive half
minus the sum over the negative half, in full turns, differs from 1 by
less than $2.78\cdot10^{-15}$. Since the support returns exactly,
the sum is an integer and equals one.
[Positive half](radial_plus.json) · [Negative half](radial_minus.json) · [Combined certificate](radial_certificate.json)

## Exact primitive centre winding spectrum

For $h=-m/d\in I$ in lowest terms with $m,d>0$, reconstruction takes
exactly $d$ primitive support blocks. Its tangent makes $-m$ turns and
its support vector makes $d$ turns about zero. The physical curve
therefore winds $-n=d-m$ times about the centre. Since $h<-1$,
$n=m-d>0$. Also $\gcd(n,d)=1$. With $\varepsilon=10^{-37}$ this
gives an exact finite enumeration at any prescribed positive $n$. Take all positive integers $d$ relatively prime to $n$ in

$$
\left[\frac{n}{1/50+\varepsilon},\,
      \frac{n}{1/50-\varepsilon}\right].
$$

For every such $d$ there is exactly one angle root with
$h=-(n+d)/d$. Distinct roots have distinct normalized pitches, so this
enumerates the primitive similarity classes of the certified family at
centre winding $-n$. Reversal of traversal reverses both geometric
indices. Multiple covers multiply both indices.

In fact the number of inequivalent primitive shapes at each sufficiently
large prescribed centre winding tends to infinity. Put
$c=(1/50-\varepsilon)^{-1}-(1/50+\varepsilon)^{-1}>0$.
Counting integers in the displayed interval by inclusion-exclusion
over the primes dividing $n$ gives
$c\varphi(n)+O(2^{\omega(n)})$ shapes, where $\varphi$ is Euler's
totient and $\omega(n)$ counts distinct prime divisors. Each squarefree
divisor in the inversion contributes a rounding error of at most two.
Moreover $2^{\omega(n)}/\varphi(n)\to0$. Its factor at $p^a\Vert n$
is $2/[p^{a-1}(p-1)]$, at most one except possibly at $p=2$. A large
prime divisor therefore makes the product small. When the primes are
bounded, at least one exponent must grow for $n$ to tend to infinity,
which also makes the product small. Since $\varphi(n)\to\infty$,
the number of shapes in this one pitch window at centre winding $-n$
is asymptotic to $c\varphi(n)$.

If $50n=d$, coprimality forces $(n,d)=(1,50)$. Otherwise
$|50n-d|\ge1$ implies $d\ge 2\cdot10^{35}$. Consequently
$n\ge(1/50-\varepsilon)d>4\cdot10^{33}-1$, which for an integer gives
$n\ge4\cdot10^{33}$. Conversely, for **each** $n\ge4\cdot10^{33}$,
choose $d=50n+1$, $m=51n+1$. The identity $51d-50m=1$ gives
coprimality and $|m/d-51/50|=1/(50d)<\varepsilon$. This proves
the exact spectrum, including the first value after the gap. Each
constructed primitive profile has cyclic image symmetry of order
$50n+1$, tangent turning $-(51n+1)$ and centre winding $-n$.
[Lean gap and realization](../../SolitonClassification/FiftyCentreWindings.lean)

Each primitive profile at $h=-m/d$ in this window also has at least
$d$ distinct image points visited at different times during its primitive
period. Indeed $m>1$, whereas a simple closed regular plane curve has
absolute tangent turning one. Some image point is therefore visited
twice. It lies away from the centre by the certified radius bound.
Its $d$ rotated copies are distinct and each is visited twice. In
particular the fifty-block curve has at least 50 distinct points
of self-intersection. This count allows tangencies and higher multiplicities.

## Hausdorff limits of the plane images

Centre each normalized expander at zero. At angle $h$ let $A(h)$ be
the full closed annulus of radii $a(h),b(h)$. These radii are continuous. The support solutions are continuous in $h$ uniformly on
each signed half-period after linear rescaling to a fixed interval,
and taking extrema preserves uniform continuity on compact sets.
The norm on a single connected block assumes every radius between
its two extrema.

For $h=-m/d$ in lowest terms the image $C(h)$ consists of the $d$
equispaced rotations of this block because $m$ permutes the residues
modulo $d$. Given a point of $A(h)$, choose a point of the block at
the same radius and rotate to the nearest angle in that grid.
The required angle correction is at most $\pi/d$. Since all curve
points belong to the annulus,

$$
d_H(C(h),A(h))\le2b(h)\sin(\pi/(2d))\le6.899\pi/d.
$$

Radial projection along rays also gives
$d_H(A(h),A(h_*))\le\max(|a(h)-a(h_*)|,|b(h)-b(h_*)|)$.
As a result, for **any** sequence of distinct reduced rationals
$h_j\to h_*\in I$, the plane images converge in Hausdorff distance
to $A(h_*)$. Indeed, bounded denominators give only finitely many
fractions in $I$, so $d_j\to\infty$. This applies in particular to
$h_j=-(51j+1)/(50j+1)$ once $j\ge4\cdot10^{33}$. At irrational
$h_*$ the complete reconstructed image is dense in the same annulus because
the iterates of one support return are dense on each circle swept by
the block. At rational $h_*$ the central image is a finite-length
smooth closed curve and has empty planar interior. Its compact image
therefore has positive Hausdorff distance from the full annulus, whose
interior contains all radii strictly between 0.378 and 6.894.
[Moving-annulus Lean theorem](../../SolitonClassification/MovingRotationAnnulus.lean)
· [Rational rotation grid](../../SolitonClassification/RationalSeamAnnulusLimit.lean)
· [Irrational orbit closure](../../SolitonClassification/IrrationalSeamAnnulus.lean)

## Reproduction

Run `python replay_radial.py` with Python 3.12 and python-flint 0.9.0.
It recomputes both full signed grids using the original polynomial
kernel in a temporary directory, validates the radial and angle
calculations and compares the final enclosures. The option
`--scalar` evaluates only the state recurrence. The discarded
sensitivity calculations in the pinned kernel never modify its state
polynomials. Both modes check every endpoint against the associated
original signed grid report. The option `--saved` checks the archived
radial reports. The previous [profile replay](../RationalRotationFifty/replay.py)
checks the shadowing estimates that connect the reset grids to true
shooting roots. The two Lean modules verify the arithmetic gap and
realization and convergence to a moving annulus from the grid bound.
