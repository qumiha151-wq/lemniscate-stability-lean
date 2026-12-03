# The off-diagonal residual of source interval 226

For the archived witness fields on the last source interval, the entry
$d_{01}=b'+c-ba$ is a real-valued trigonometric polynomial in time and
space. The absolute value at **every** pair of phases is at most the
recorded coefficient sum divided by $40F^4$, with $F=2^{42}$. The theorem
uses the rounded centers of the four fields in this expression. A separate
verified estimate transfers their bounds to the unrounded fields.

Lean starts from the three original integer witness arrays. Write
$D,C,B,A$ for the integer Fourier polynomials whose trigonometric
evaluations equal $Fb',Fc,Fb,Fa$. Lean forms their rounded coefficients,
reflects the spatial modes by complex conjugation, and computes the real
and imaginary integer evaluations of $F(D+C)-BA$. At the level of actual
trigonometric values, this polynomial equals $F^2d_{01}$. The
two-variable index is $3680+433j+k$. The output satisfies $|j|\le8$,
$|k|\le216$, so distinct frequencies give distinct indices. Both components
fit in 8192 signed digits in base $2^{128}$. The verified coefficient bounds
are strictly smaller than half this radix.

Adding half the radix at each digit gives ordinary unsigned digits.
Dividing the integer into halves recursively and adding the absolute
values of the debiased digits returns the exact sum of the absolute
real and imaginary coefficients. Lean proves this identity for any valid
digit width and any binary subdivision depth. The equality with the
archived row is recomputed by kernel reduction from the integer arrays.
The angular Fourier character gives the resulting pointwise bound.

For the two diagonal residuals, the same proof identifies each true
Fourier coefficient sum with a completely specified signed integer readout
from the raw coefficients. The project also supplies the actual integer
expressions and widths for those readouts. The concrete equality with each
archived diagonal sum is a separate computation.

[Integer calculation](../../../Migration/CrossRaw226.lean) ·
[Signed digit proof](../../../Migration/BalancedFourier.lean) ·
[Evaluation of the actual input](../../../Migration/CrossRawEvaluation.lean) ·
[Uniform off-diagonal bound](../../../Migration/CrossRawResidualEval.lean) ·
[Diagonal reduction to explicit integers](../../../Migration/CrossRawDiagonalEval.lean) ·
[Project audit](RawCross226Verification.json)
