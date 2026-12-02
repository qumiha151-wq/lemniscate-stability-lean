# Counting all double points of the rational near-sixfold expanders

Let \(\delta=p\pi/q\) be in the [verified near-sixfold interval](../RationalSeamFamily/RationalSeamFamily.md), with \(p,q>0\) coprime. Work at expansion coefficient one and fix the expansion center at the origin. There are two angles \(0<B<A<\delta\), defined by the actual first half-arc. The number of ordinary transverse double points in one primitive image is exactly

\[
  q\left(p-1+2\#\{j\in\mathbb Z:B< j\pi/q<A\}\right).
\]

For each of \(A,B\) that is an integer multiple of \(\pi/q\), there are also \(q\) ordinary quadratic tangencies. All other points have a single parameter preimage in the parameter circle. In particular there are no triple points. For sequences of distinct reduced fractions tending to \(1/6\), the number of transverse double points divided by \(q^2\) tends to a constant strictly between \(0.233\) and \(0.246\). The full count and its limit below are written proofs, with [a rational arithmetic check](verify_polar_extrema.py) on the actual Lean state boxes.

## The two angular extrema

Use \(P=X\cdot N,\ Q=X\cdot T\) and let \(k,\phi\) be the curvature and lifted tangent angle. In the plotting frame
\[
  z=(-P+iQ)e^{i\phi},\qquad z'=i e^{i\phi},\qquad
  (|z|^2)'=2Q,\quad (\arg z)'=-P/|z|^2 .
\]
Write \(\ell\) for the half-arclength and \(t_i=ih\) for the 336-step mesh from the [true shooting trajectory](../SixfoldStateTapes/SixfoldStateTapes.md). Both seams have \(Q=0\). On \([0,t_{40}]\) the checked endpoint boxes and coordinate speed bounds give \(k\ge2,\ P\le-1.8\), hence \(Q'=1+kP<0\). On \([t_{40},t_{304}]\) they give \(Q\le-1/4\). On \([t_{304},\ell]\) they give \(k\le-1.8,\ P\le-1/5\), hence \(Q'>0\); the actual \(\ell\) is in \((t_{304},t_{336}]\). Thus \(Q<0\) in the open half-arc, the radius strictly decreases there and the terminal radius is positive.

The curvature has a unique simple zero and changes from positive to negative. Therefore \(P'=-kQ\) changes from strictly positive to strictly negative. At nodes \(125,126,255,256\) the signs of \(P\) are respectively \(-,+,+,-\). Thus there are exactly two simple zeros of \(P\), one in \((t_{125},t_{126})\), one in \((t_{255},t_{256})\). Let \(A\) and \(B\) be the lifted polar angles there, in that order. In the open half-arc the vector \(-P+iQ\) lies in the lower half-plane, and its argument may be taken in \((-\pi,0)\); at both endpoints its real part is positive. At each zero of \(P\) the polar angle equals \(\phi-\pi/2\). Because \(\phi'=k\) has constant sign on each of the two node intervals, their endpoint angle boxes suffice:
\[
   0.2041<A<0.2120,\qquad 0.0885<B<0.0987 .
\]
In particular the lifted polar angle runs strictly from \(0\) to \(A\), then to \(B\), then to \(\delta\). Its two extrema are nondegenerate because \(P'\ne0\) there. All coordinate inequalities above hold on the entire shooting box. The check parses the actual integer box definitions included in the independent Lean classification project. The between-node estimates use the distance \(h/2\) to the nearer endpoint.

## Preimages and transversality

At a strictly intermediate radius, strict radial decrease gives exactly one first-half arclength \(s\). In the full curve the material labels at this radius consist of \(q\) rotated copies of this point and \(q\) rotated copies of its reflection in the first seam line. Each of these two orbits consists of \(q\) distinct points, since the radius is nonzero and the rotations are all \(q\)th roots of unity. The two orbits are either disjoint or identical. They are identical exactly when the lifted polar angle is an integer multiple of \(\pi/q\). In that case each point has precisely two preimages. At each endpoint radius, neighboring tiles meet at the same seam label, and its \(q\) rotated positions are distinct. There are no additional preimages there.

As a function of radius, the first arc is smooth locally at every interior point because its radial derivative is strictly negative. At a mirror line, the two curves in polar coordinates have angular coordinates \(\beta+f(r)\) and \(\beta-f(r)\). If \(f'\ne0\) the two tangents are distinct. At either of the two critical angles, \(f'=0\) and \(f''\ne0\), giving quadratic tangency. There is one regular preimage on the first half-arc for each of the \(p-1\) strictly intermediate grid angles outside \((B,A)\), including grid angles equal to \(A\) or \(B\). A grid angle in \((B,A)\) has three regular preimages there, at distinct radii. A grid angle equal to either endpoint of this open interval has one additional critical preimage. Multiplying by the orbit size proves the formulas, including the assertions about all preimages.

## The limiting coefficient

The unique local shooting root depends continuously on \(\delta\), and evaluation of its regular ODE trajectory on the compact first arc depends continuously on the shooting parameters. Each of the two strict sign-changing zeros in its fixed node interval varies continuously: any accumulation point for a convergent sequence of zeros is a zero for the limiting parameter and uniqueness identifies it. Write \(A_*,B_*\) for the angles at \(\delta=\pi/6\). The number of integers in an open interval differs from its length by at most one, so for any distinct reduced fractions \(p/q\to1/6\), the limit of the normalized transverse count is
\[
     \frac16+\frac{2(A_*-B_*)}{\pi}.
\]
Substitution of the verified endpoint boxes gives the bounds in the first paragraph. This involves the neighboring primitive curves with \(q\to\infty\). The curve exactly at \(1/6\) has \(p=1,\ q=6\); the formula gives zero self-intersections, consistent with its verified embedding.
