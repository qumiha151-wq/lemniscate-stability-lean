# Finite-strip rigidity for closed elastic similarity profiles

Let a closed arclength-parametrized planar immersion satisfy the free elastic similarity equation with dilation coefficient $a$, rotation coefficient $b$, and arbitrary translational part. Write $L>0$ for a full period of the immersion and $k$ for its signed curvature. The following widths use physical arclength.

* If $k$ extends holomorphically to $|\operatorname{Im}z|<34L$, it is constant, so the immersion traverses a round circle.
* If $k$ extends single-valuedly and meromorphically to $|\operatorname{Im}z|<68L$, it extends single-valuedly and meromorphically to the whole plane. The immersion is a covered round circle or a covered Bernoulli lemniscate. In the latter case $b=0$.
* The certified primitive rotating solution with exactly two double points admits no such meromorphic extension to $|\operatorname{Im}z|<68L$. This gives an absolute upper bound in units of its real arclength period. The constants are explicit sufficient bounds. Their optimal values are undetermined.

## Proof

Set $M=\max_{[0,L]}|k|$ and $B=\int_0^L k^2\,ds$. For a nonconstant profile the real curvature takes both signs. Its oscillation on one period is at least $M$. The sharp energy-length inequality gives $L B\ge4\pi^2$, hence $LM\ge1$. The stress identities give $a>0$, $2aL^2\le B^2$, and $16(b/a)^2<LB$. Since $B\le LM^2$, these imply $a\le M^4$ and $|b|\le LM^5$.

Suppose the curvature is holomorphic near a closed disk of radius $L$ and satisfies the scalar stress equation there. Maximize $(L-|w-z|)|k(w)|$ on the disk about $z$. At a maximizing point let $d$ be the remaining distance to its boundary and put $A=d|k(w)|$. If $k(z)\ne0$ then $d>0$. Cauchy's estimates on the disk of radius $d/2$, substituted into the scalar equation, give

$$
A^6\le 2304 A^2+128 A^4+2|a|d^4 A^2+8|b|d^4 A .
$$

Since $d\le L$, the last two coefficients $|a|d^4$ and $|b|d^4$ are bounded by $(LM)^4$ and $(LM)^5$. If $A>16 LM$, substitute $X=A/16>LM\ge1$. The right side is at most $(2304\cdot16^2+128\cdot16^4+2\cdot16^2+8\cdot16)X^6<16^6 X^6$. Thus $|k(z)|\le16M$.

In the strip of half-width $34L$, each point on the circle of radius $32L$ about a real arclength admits such a disk. Cauchy's first derivative estimate on that circle gives $|k'(s)|\le M/(2L)$ on the real axis. The oscillation on one period is then at most $M/2$, which contradicts the lower bound $M>0$. The complex scalar stress equation used here follows from the real similarity law by the meromorphic identity theorem.

Now take a meromorphic strip of half-width $H=68L$ and use the normalized representative. If it is holomorphic on its central half, the preceding result applies. Otherwise take a pole $x$ in the central half. The physical scalar equation and pole-germ uniqueness make the curvature odd under reflection through $x$ on the common domain. Conjugation symmetry gives the opposite reflection at the conjugate pole. Their composition yields the period $2(x-\bar x)$ on overlapping translates. Its imaginary magnitude is $4|\operatorname{Im}x|<2H$, so those translates cover the plane. Gluing them preserves the given germ at every point of the original strip. The global meromorphic classification now gives the two stated geometric families.

The rotating solution has nonconstant curvature of both signs and a nonzero rotation coefficient, so neither classified alternative applies. General similarity curves with narrower single-valued strips remain part of the open classification problem.

## Lean verification

The public geometric theorem is [finite_strip_circle_or_bernoulli](../../SolitonClassification/FiniteStripClassification.lean). The existence theorem for an actual rotating immersion is [exists_two_crossing_no_finite_strip](../../SolitonClassification/TwoCrossingFiniteStrip.lean). The proof of vertical periodicity, with agreement on every original germ, is [strip_pole_extension](../../SolitonClassification/StripPolePeriod.lean).
