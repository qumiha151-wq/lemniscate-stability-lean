# Raw Fourier fields on source intervals 176 through 199

Together with the previously registered inputs on intervals 200 through 226,
these 24 source intervals give 51 consecutive rows of the Riccati table.
Lean identifies their ordered row list with the corresponding slice of the
original table. Each interval has four arrays of integer Fourier coefficients.
The kernel computes nine pairs of sums, one for the rounded coefficients and
one for the rounding errors of each field. The reconstruction script compares
each exported array with the original numerical archive and checks its hash.

For a source with real coefficients at spatial frequency zero, the rounded
center of each of the nine fields is the evaluation of its complex Fourier
polynomial at every pair of time and space phases, with the common grid
factor. Three identities for the coefficient sums of the residual polynomials
then give both matrix inequalities for the unrounded fields. The identities
on source interval 226 have a [complete kernel proof](RawMatrix226.md).
Other intervals still require their own residual coefficient calculations.

[Ordered source intervals](../../../Migration/FourierBatch176to226.lean) ·
[Field character](../../../Migration/FourierCertifiedCharacters.lean) ·
[Three coefficient sums and the matrix](../../../Migration/FourierRealSourceMargin.lean) ·
[Verification record](Source176to199Verification.json)
