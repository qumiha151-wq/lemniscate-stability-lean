# Propagating Fourier input errors on the 181 source intervals

Rounding each of the nine Fourier fields to a grid of width $2^{-42}$ changes each entry of the Riccati matrix. The Lean proof bounds those changes at every pair of time and spatial phases. The row for each source interval records a bound for the magnitude of each rounded field, a bound for its rounding error, and three sums of absolute integer coefficients for the rounded residual polynomials.

For two pointwise values $x,y$ with rounded values $x_0,y_0$, write $|x_0|\le X$, $|y_0|\le Y$, $|x-x_0|\le e$, $|y-y_0|\le f$. The error in $xy$ is at most $Xf+Ye+ef$. The theorem `Rounding.matrix_margin` applies this inequality to the actual Riccati entries, including the fourth power of curvature. Given the nine field enclosures and three center residual bounds, it yields a lower bound on each diagonal entry after subtracting the absolute value of the off-diagonal entry.

Lean evaluates both required rational inequalities on all 181 rows. It also checks the charge in each row against the two corresponding physical time subdivisions. Three of these source rows use the curvature-only estimate instead. This leaves 356 coefficient-based physical subdivisions, in addition to the 98 curvature-only subdivisions described in [the coefficient proof](CoefficientProof.md).

The field enclosures and three integer coefficient sums per source row are inputs to this Lean layer. The [two polynomial multiplication programs](CoefficientProof.md) independently reproduce all 543 integer sums. The comparison of the continuous flow with the numerical trajectory also uses the geometric and evolution estimates in the migration proof.

To regenerate the Lean source rows from the restored witness and angle archives, put the existing verification programs in the same directory as this script and run

```
python rounding_rows.py --inputs RESTORED --records coefficient-records.xz.b64 --output LEAN_DIRECTORY --check
```

The generator checks the source hashes through the original certificate assembly, reconstructs all nine field pairs, and compares the three exact rational rounding errors for each interval against the published coefficient records.
