# Signed Fourier polynomials and coefficient widths on interval 226

The rounded trigonometric field has an exact complex Laurent polynomial representation. For each positive temporal frequency the expansion uses both temporal signs. For positive spatial frequencies it also inserts the conjugate term at the two negated frequency indices. The reflection negates the already rounded imaginary coordinate, so it also handles half-grid ties. At spatial frequency zero the archived input is real. A positive spatial derivative annihilates this frequency. The resulting polynomial evaluates at every pair of real phases to $F$ times the real rounded field, where $F=2^{42}$. Lean checks the zero-frequency condition on all four arrays of source interval 226 and specializes the equality to its nine fields. [General complex identity](../../../Migration/FourierCenterCharacter.lean) · [Nine field identities](../../../Migration/FourierSource226Characters.lean)

For a Laurent polynomial $P$, write $W(P)=\sum_k(|\Re P_k|+|\Im P_k|)$. Addition and subtraction satisfy the triangle inequality for $W$, and convolution satisfies $W(PQ)\le W(P)W(Q)$. Each of the nine rounded polynomials on interval 226 has $W\le16F$. Lean obtains these bounds from the archived integer center sums, including repeated or conjugate-reflected terms at the same frequency. [Weight inequalities and raw sums](../../../Migration/FourierCoefficientWeight.lean)

Let $V,W,J,C,B,A,D_C,D_B,D_A$ denote the nine unnormalized integer-coefficient polynomials. The cleared off-diagonal residual $F(D_B+C)-BA$ and the second diagonal residual $-F^2-100V^2+40FD_A+80FB-40A^2$ each have coefficient weight below $2^{127}$. The first diagonal residual

$$39F^4+120F^2W^2+140F^2VJ+50V^4+40F^3D_C-40F^2B^2$$

has weight below $2^{191}$. These estimates bound the absolute value of each individual real and imaginary digit for signed radix recovery. The exact sums of the residual coefficients are a separate part of the product computation. [Three strict width bounds](../../../Migration/FourierSource226Weights.lean) · [Kernel audit](CenterCharacter226Verification.json)
