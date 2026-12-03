# Exact integer evaluations of the Fourier coefficient products

The three residuals in the [spectral estimate](CoefficientProof.md) use products of finite Fourier series in a temporal and a spatial variable. Their signed real and imaginary coefficients are integers after clearing the common denominator. Two facts allow an independent product verifier to check coefficients using ordinary integer arithmetic.

Suppose the residual and a proposed replay have spatial degree at most $K$. The map from temporal and spatial indices $(j,k)$ to the single exponent $j(2K+1)+k$ is injective for $-K\le k\le K$. Indeed, equality of two exponents makes the difference of the spatial indices a multiple of $2K+1$, while its absolute value is smaller than $2K+1$. A common shift of all resulting exponents makes the indices nonnegative. Products require the same final shift on all summands.

Let $P,Q$ be ordinary integer polynomials of degree less than $n$. If $B>0$ is an integer with $|P_i-Q_i|<B$ for all $0\le i<n$, then

$$P(B)=Q(B)\quad\Longrightarrow\quad P=Q.$$

The difference of the constant coefficients is a multiple of $B$, hence zero. Removing the equal coefficients and dividing the integer equality by $B$ gives the next equality. Induction handles negative coefficients and zero padding. The bound on differences can be obtained before computing individual product coefficients, for example by the triangle inequality and the product rule for sums of absolute coefficients. The equality of the large integers alone would allow carries and does require the bound.

The cyclic replay works modulo $B^n-1$. Suppose $B\ge2$ and the stronger bound $|P_i-Q_i|\le B-2$ holds. For $n>0$, the absolute difference between the two evaluations is at most $B^n-2$. This follows by induction after separating the constant coefficient. Consequently their congruence modulo $B^n-1$ forces equality as integers, and the first theorem gives coefficientwise equality. The strict margin excludes the ambiguity of two distinct digit strings at the endpoints of the cyclic encoding interval.

Lean proves the index injection and both polynomial identity theorems directly for signed integers. For each of the 181 source intervals, the recorded width is 23 bytes (intervals 54–64 and 170–226) or 24 bytes (intervals 46–53 and 65–169). With $B$ equal to two raised to the number of bits, Lean recomputes the triangle bounds from the nine centered input norms and checks that two coefficient arrays satisfying those bounds have coefficient differences at most $B-2$. The check covers all three residuals. Instantiation on each archived product still requires its coefficient estimates, degrees and integer congruence. The [archived ordinary-polynomial and cyclic replays](IndependentProductVerification.json) were checked externally. [Integer identities](../../../Migration/RiccatiPackedProduct.lean) · [181 width checks](../../../Migration/RiccatiProductWidths.lean) · [Project audit](PackedVerification.json)
