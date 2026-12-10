# Exact off-diagonal bound on source intervals 224 through 225

For each of the 2 source intervals, Lean starts with the original
witness arrays; it forms the complete rounded polynomial for the off-diagonal
entry and checks the sum of the absolute real and imaginary Fourier
coefficients. The program encodes the time and space indices as digits at
distinct positions in base $2^{128}$. The verified input rectangles and
the coefficient weight bound guarantee the positions fit and there is no carry.

For every pair of time and space phases, the absolute value of the
unrounded off-diagonal entry is at most

$$
\frac{\mathrm{normX}}{40 F^4}
+\frac{\mathrm{errorX}}{40 D^4}, \qquad F=2^{42},
$$

where $D$ is the row denominator. Each charge and coefficient sum belongs
to its own source row. The result controls one of the three matrix entries.
The two diagonal entries require their own computations.

[General packed coefficient proof](../../../Migration/FourierPackedCrossSource.lean) ·
[Unrounded field estimate](../../../Migration/FourierCross225Pointwise.lean) ·
[Verification records](Cross224to225Verification.json)
