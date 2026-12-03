# From signed Fourier frequencies to the row 226 matrix margin

For a Laurent polynomial \(P\) with Gaussian integer coefficients \(c_{j,k}\), the Fourier weight used by the migration estimate is \(\sum_{j,k}(|\operatorname{Re}c_{j,k}|+|\operatorname{Im}c_{j,k}|)\). An exact integer encoding must preserve this sum, including the individual contributions at negative time and space frequencies.

Suppose \(P\) is supported in the rectangle \([j_0,j_1]\times[k_0,k_1]\). Take a positive stride \(S>k_1-k_0\) and choose an integer shift \(d\) and a natural number \(n\) so that
\[
0\le d+j_0S+k_0,\qquad d+j_1S+k_1<n.
\]
The index for \((j,k)\) is \(i=d+jS+k\). The Euclidean quotient and remainder of \(i-d-k_0\) by \(S\) recover \(j\) and \(k-k_0\). Lean verifies both inverse identities on the required domains. Frequencies outside the support contribute zero. This gives the exact weight as the sum of the absolute values of the \(n\) real and imaginary integer digit pairs. For every positive integer base \(B\), Lean also proves
\[
 \sum_{i=0}^{n-1}a_i B^i+\mathrm i\sum_{i=0}^{n-1}b_i B^i
   =B^d\sum_{j,k}c_{j,k} B^{jS+k}.
\]
Negative powers on the right are interpreted in \(\mathbb C\). The integer coefficients and their rectangular supports are proved closed under addition, subtraction and multiplication. [Generic Lean proof](../../../Migration/RiccatiRadixGeometry.lean)

For row 226, the kernel checks the maximum time and space frequencies directly on the four original arrays. It transports their bounds through reflection, rounding, formation of all nine fields and multiplication into all three residuals.

| Residual | Time range | Space range | \(S\) | \(d\) | \(n\) |
|---|---|---|---:|---:|---:|
| Upper diagonal | \([-40,40]\) | \([-388,388]\) | 777 | 31512 | 65536 |
| Lower diagonal | \([-20,20]\) | \([-216,216]\) | 433 | 8876 | 32768 |
| Off diagonal | \([-8,8]\) | \([-216,216]\) | 433 | 3680 | 8192 |

All three rows in the table have proofs of integrality and injective indexing for the actual polynomials. [Row 226 support proof](../../../Migration/FourierSource226Boxes.lean)

Write \(F=2^{42}\), and let \(W_0,W_1,W_X\) be the respective coefficient weights. At every time and space phase, the matrix estimate for the rounded centers follows from the three inequalities
\[
 40F^4|R_{00}-1/40|\le W_0,\qquad
 40F^2|R_{11}-1/40|\le W_1,\qquad F^2|R_{01}|\le W_X.
\]
The kernel derives them by evaluating the actual polynomials and applying the Fourier triangle inequality. The theorem \(\texttt{raw_matrix_margin_of_weights}\) then gives both matrix margins on the unrounded fields at every phase if \(W_0=\texttt{norm0}\), \(F^2 W_1=\texttt{norm1}\), and \(40F^2 W_X=\texttt{normX}\). Here the three integer norms belong to the certified row. The packed integer evaluations supplying these three numerical identities are separate inputs to this theorem. [Matrix-margin proof](../../../Migration/FourierSource226Margin.lean)
