# An independent certificate for the initial supporting line

The corrected 500-mode launch lies entirely above the horizontal axis after the rigid motion used in the migration example. The rational certificate below gives a lower bound of $0.001800657840271$ for its height. It applies at every material label. It uses the initial angle table and its two exact corrections. The later flow and its terminal height do not enter the calculation.

Let $T=e^{i\theta}$, $g=\langle T\rangle$, and write $h$ for the centered vertical primitive with $h'=8\operatorname{Im}(T-g)$ and $\langle h\rangle=0$. Here brackets denote the mean over the spatial period $2\pi$. After the prescribed half-turn and translation the true initial height is $9/40-h$.

Three finite trial polynomials have coefficient denominator $2^{52}$. The polynomial $P$ approximates the tangent, $H$ approximates the unreflected height, and $G$ is real with $G^2$ approximating $223/1000-H$. The degrees are $3584$, $3584$, and $1536$, respectively. Selecting the coefficients by FFT only affects the choice of trials. The verification uses integer coefficients and the rational angle at zero.

| Quantity | Certified upper bound |
| --- | ---: |
| $\|P'-i\theta'P\|_\infty$ | $11496485/10^{15}$ |
| $\lvert P(0)-T(0)\rvert$ | $1391/10^{15}$ |
| $\|T-P\|_\infty$ | $80476784/10^{15}$ |
| $\|H'-8\operatorname{Im}(P-\langle P\rangle)\|_\infty$ | $1328349/10^{15}$ |
| $\|223/1000-H-G^2\|_\infty$ | $190319461547/10^{15}$ |

Multiplication by $e^{-i\theta}$ preserves lengths. Differentiating $e^{-i\theta}P$ therefore gives $\|T-P\|_\infty\le |P(0)-T(0)|+2\pi\|P'-i\theta'P\|_\infty$. The Taylor polynomial of $e^{iz}$ through degree 32 at the exact rational $z=\theta(0)$ has remainder bounded by $|z|^{33}/33!$ along the real axis.

The zero Fourier mode of $H$ is exactly zero. If $E=\|T-P\|_\infty$ and $D$ is the certified height derivative residual, then $\|(h-H)'\|_\infty\le16E+D$. Both heights have mean zero, so subtracting the mean and integrating the pointwise difference between two labels gives $\|h-H\|_\infty\le2\pi(16E+D)$. The nonnegative square bounds $H$ from above. Substituting the unrounded rational residual bounds and $2\pi<7$ gives $h\le 0.223199342159729$ on the entire circle.

The standard-library verifier reads the dyadic witness and authenticates the original coefficient file by SHA-256. Each complex convolution is exact. Evaluation and balanced decoding at an integer radix wider than twice the maximum possible error coefficient are equivalent to ordinary polynomial multiplication. The verifier bounds each trigonometric residual by the sum of absolute real and imaginary coefficients. Running `python certificate.py` replays the bounds. The optional `--generate` flag uses NumPy to select a new trial. [Integer verifier](certificate.py) · [Trial coefficients](support_witness.json)

Lean verifies the unitary tangent estimate, the exact mean of the centered height, and the implication from the finite trial bounds to initial height at least $1/1000$. The last implication holds for every real material label. At this revision the integer witness itself is evaluated by the accompanying independent verifier. [Tangent comparison](../../../Migration/ReferenceTangentComparison.lean) · [Centered height](../../../Migration/ReferenceHeightMean.lean) · [Whole-curve height criterion](../../../Migration/ReferenceSupportComparison.lean)
