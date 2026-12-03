# Lower diagonal of the Riccati matrix on source interval 226

Let $D_{11}$ and $D_{01}$ be the lower diagonal and off-diagonal entries
of the Riccati matrix formed with the unrounded fields on the last source
interval. For every real time phase and every real space phase,

$$
D_{11}-|D_{01}|\ \ge\ \frac1{40}-
\frac{\mathrm{charge}_{226}}{\mathrm{scale}}=0.024520525891.
$$

To bound the lower diagonal, take the integer Fourier polynomials
$V,D_a,B,A$ of the rounded fields, with $F=2^{42}$. The lower
diagonal residual has numerator

$$
-F^2-100V^2+40F D_a+80FB-40A^2 .
$$

The two-dimensional Fourier frequencies are encoded by powers of
$2^{128}$. The coefficient norm is the sum of the absolute values of the
real and imaginary parts of every Fourier coefficient. For this numerator,
its coefficient norm times $F^2$ equals the integer recorded in the
original certificate as `certifiedRow.norm1`.

Lean checks each temporal strip against its original integer array and
evaluates the polynomial at the resulting integers. For each of the two
output components, it verifies the absolute coefficient sum on 32 blocks
of 1024 digits and joins the blocks with a proved digit identity. The
pointwise Fourier bound holds for all phases because each Fourier
character has modulus one. The [off-diagonal estimate](RawCross226.md)
and the input rounding bounds then give the inequality for the original
fields. The other matrix diagonal requires its own coefficient calculation.

[Integer identity](../../../Migration/CrossRawLowVerified.lean) ·
[Unrounded lower diagonal](../../../Migration/CrossRawLowMargin226.lean) ·
[Complete matrix estimate and verification record](RawMatrix226.md)
