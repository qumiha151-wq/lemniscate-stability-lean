# Spectral estimate from the original arrays on interval 226

At every pair of real time and space phases on the last source interval,
the symmetric Riccati matrix $M$ of the unrounded Fourier fields satisfies

$$
 (u,v) M (u,v)^{\mathsf T}\ \ge\
 0.024520525891\,(u^2+v^2)\qquad (u,v\in\mathbb R).
$$

The original input is one angular array and three witness arrays.
The proof evaluates the three residuals, checks their archived integer
coefficient sums and then includes the errors from rounding each input.
The number in the inequality is the exact rational
$1/40-479474109/10^{12}$.

This pointwise estimate also gives an integrated estimate for every
periodic twice continuously differentiable normal variation $z$. Write
$\beta=4096/18741$, use the spatial variable $y$ with angle $\beta y$,
and integrate over one full period $[0,2\pi/\beta]$. With $Q$ the
quadratic form defined by the curvature and its first two spatial
derivatives on this interval, the conclusion is

$$
  Q[z] + 0.024520525891\int (z^2+(z')^2)\,dy
   \ \le\ \int z^2\,dy .
$$

The finite Fourier sums supply all the required differentiated witness
fields and match at the ends of the period. Completing the square and
integrating the boundary derivative gives the estimate on every such
variation. Extending the numerical verification to other intervals and
comparing the reference curve with the nonlinear evolution are separate
steps in the migration proof.

[Three matrix entries and integrated estimate](../../../Migration/CrossRawMatrix226.lean) ·
[Spatial differentiation and period](../../../Migration/CrossRawSpatialClock.lean) ·
[Integration by parts on the actual input fields](../../../Migration/CrossRawSpectral226.lean) ·
[Verification record](RawMatrix226Verification.json)
