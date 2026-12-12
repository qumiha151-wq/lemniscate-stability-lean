# Verified contraction for the first archive

[QuarterKernelMoments.lean](../../Migration/QuarterKernelMoments.lean) proves
**archive_change** for every window index using only the integer coefficients
of [FourierEarly000Angle.lean](../../Migration/FourierEarly000Angle.lean).
It applies the [contraction estimate](QuarterMomentsActual.md) to the
actual path. All thirteen entries in
[MomentTable](../../Migration/QuarterMomentTable.lean) are proved by
[kernel_table](../../Migration/MomentLedger.lean).

## Direct scans

Write $D=2^{57}$ and let $z=(a+ib)/D$ be one archived coefficient at
spatial index $n\ge 0$. Its two spatial modes have coefficients $z$ and
$\bar z$. At positive time index, each mode splits equally between opposite
time frequencies. For integer coordinates put
$$
 c(a,b)=2(|a|+|b|)-\min(|a|,|b|).
$$
The bound $2|a+ib|\le c(a,b)$ follows by squaring and ordering the two
absolute values. Thus the contribution to the joint Laurent mass of the
$k$th derivative is at most $n^k c(a,b)/D$.
[MomentEntryCost](../../Migration/MomentEntryCost.lean) also handles the
error in rounding the first derivative and the static second derivative
energy.

The [eleven time rows](../../Migration/MomentTotals.lean) are checked
piece by piece in the Lean kernel. Each piece carries a proof of strict
ordering of its spatial indices. This implies disjoint support inside each
row, including the reflected negative spatial frequencies. For the
per-frequency bounds we use that the differentiated zero mode vanishes.
We bound the sum over time for any one spatial frequency by the sum over
rows of the separate spatial maxima. The static second derivative energy
is additive by disjointness. These steps are proved in
[MomentRowBounds](../../Migration/MomentRowBounds.lean).

## The static square

Let $p$ retain the zero time row of the slope for $|n|\le500$, rounded
componentwise to multiples of $1/4096$ with ties away from zero.
[MomentClip](../../Migration/MomentClip.lean) proves the agreement of this
operation with integer division. For $P=4096p$ we supply a signed
Gaussian integer array $Q$ encoding $2P^2$. Its constant mode is entered
at half amplitude because the spatial encoding adds two conjugates there.

Shift $P,Q$ by $500,1000$ powers of the spatial variable respectively.
The resulting ordinary polynomials satisfy
$$
 2(X^{500}P)^2-X^{1000}Q=0 .
$$
[MomentSquareData](../../Migration/MomentSquareData.lean) checks that
both integer components of the difference evaluate to zero at $X=2^{80}$,
and that every coefficient has absolute value strictly below this radix.
Reducing modulo the radix and dividing out successive powers forces all
coefficients to vanish. [MomentSquareWords](../../Migration/MomentSquareWords.lean)
uses the earlier polynomial packing theorem for this implication.
[MomentWordEvaluation](../../Migration/MomentWordEvaluation.lean) recovers
the Laurent product identity by evaluating on the unit circle and
extracting coefficients.

For $d=2\cdot4096^2$ the resulting
[square estimates](../../Migration/MomentSquareResult.lean) are
$$
 L(p^2)\le\frac{8972304815292}{d}\le268000,\qquad
 E(p^2)\le\frac{93157241012830057058416}{d^2}\le83000000 .
$$
The proof uses kernel reduction for each concrete identity. It requires
no external checker output.

## Scope

The theorem **solution_of_grid** now takes the initial closed material
curve with its period and starting position, and one finite numerical
premise **gridComparison** for the residual. It gives existence,
uniqueness and tracking on the four consecutive windows of the first
archive. The residual comparison and the continuation to a geometric
migration event remain separate tasks.
