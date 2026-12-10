# Packed evaluation of Fourier coefficient weights

The Laurent-polynomial evaluation gives two signed integers, one for the real parts and one for the imaginary parts. Lean obtains each sum of absolute coefficients with a fixed number of whole-integer operations.

Write $B=2^b$ and $H=B/2$. Adding the repeated digit $H$ to the signed evaluation produces unsigned digits $u_j=c_j+H$. A bitwise intersection with the repeated high bit, followed by division by $H$, gives a packed integer whose digits are 1 exactly where $c_j\geq0$. Multiplying by $B-1$ turns each 1 into a complete digit mask. Another bitwise intersection keeps the corresponding $u_j$. Lean proves that subtracting $H$ in the selected positions, doubling the result, and subtracting the original signed value produces the packed digits $|c_j|$.

Since $B\equiv1\pmod{B-1}$, reducing this last integer modulo $B-1$ recovers the sum of its digits modulo $B-1$. The Fourier weight is below $H$, so the residue equals the exact sum. The same bound guarantees that the packed value fits the allocated digit count.

[Digit mask](../../../Migration/FourierDigitMask.lean) · [Exact decoding](../../../Migration/FourierFastNorm.lean) · [Transfer to Fourier weight](../../../Migration/FourierFastWeight.lean)

The off-diagonal bounds now cover source intervals 215 through 226. Zero spatial frequency is real for all four archived arrays on each of intervals 170 through 226. For any of these sources the verified periodic integration theorem takes the three coefficient weights as input.

For interval 225, Lean verifies all three weights directly from its original arrays. For every time and space phase the real matrix is bounded below by $24400699379/10^{12}$ times the identity. The corresponding integral bound holds for all twice differentiable periodic variations with continuous second derivative and periodic first derivative. [Interval 225 matrix and integral](../../../Migration/FourierSpectrum225.lean)
