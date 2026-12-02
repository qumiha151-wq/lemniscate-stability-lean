# The residual of a full angular trajectory for closure500

An explicit piecewise polynomial is available for every normalized time from zero to \(T=10915267802734746664960/2^{83}\), approximately \(0.0011286122384058085\). Its continuous angular equation residual has time-integrated spatial \(L^2\) norm below \(4.94479\times10^{-6}\). Both space and time are continuous in this statement. The path starts near the rigorously closed angle specified in [ClosedAngleCandidate](../ClosedAngleCandidate/ClosedAngleInput.md).

This result concerns a defined approximate trajectory. A bound on the distance from the nonlinear evolution, including its vertical mean and final heights, is still required for whole-curve migration. The true solution on seven initial intervals is treated in the separate [AngularTimeSlab study](../AngularTimeSlab/AngularTimeSlab.md).

## The reference and the estimates

Space has period \(2\pi\). Each of the 227 time intervals uses a polynomial of degree ten in the rescaled variable \(s\in[-1,1]\). Spatial Fourier degrees range from 97 to 4095. For \(k\ge0\) the coefficient of \(\exp(ikx)T_l(s)\) is \((r_{lk}+i\,q_{lk})/2^{57}\). The negative coefficients are the complex conjugates. The time knots have common denominator \(2^{83}\). The stored scalar Chebyshev coefficients are exact binary64 numbers. Their first component is the reference for \(\ell=\log(\rho/8)\).

Set \(v=\theta_x,\ w=\theta_{xx}\), and let \(D\) be the zero-mean primitive. The defects are
\[
 R=\theta_\tau+\theta_{xxxx}+\tfrac52v^2w-vD(w^2-v^4/2),\qquad
 R_\ell=\ell_\tau+\langle w^2-v^4/2\rangle .
\]
Use normalized spatial measure \(dx/(2\pi)\), \(W(f)=\sum_k|f_k|\) and \(W_{-2}(f)=\sum_k|f_k|/(1+k^2)\).

| Continuous-time quantity | Certified upper bound |
|---|---:|
| \(\int_0^T W(R)\,d\tau\) | \(6.47868\times10^{-5}\) |
| \(\int_0^T\|R\|_{L^2}\,d\tau\) | \(4.94479\times10^{-6}\) |
| \(\int_0^T W_{-2}(R)\,d\tau\) | \(2.71813\times10^{-8}\) |
| \(\int_0^T\sum_{|k|\le16}|R_k|\,d\tau\) | \(8.57098\times10^{-7}\) |
| \(\int_0^T\sum_{|k|>m(\tau)}|R_k|\,d\tau\), with \(m\) the local reference degree | \(1.20763\times10^{-7}\) |
| \(\int_0^T|R_\ell|\,d\tau\) | \(4.40199\times10^{-9}\) |

The jumps at slab interfaces are accounted for separately. Including the exactly closed initial condition's distance from the first polynomial, the sum of Wiener jumps is below \(7.50503\times10^{-12}\). Their sum with weight \(1+k^2\) is below \(2.21792\times10^{-5}\). Their sum with initial-data weight \(1+h k^4\) on each incoming slab of width \(h\) is below \(9.43681\times10^{-9}\). The closed initial data use the two-parameter root box identified in the candidate study. The jump calculation uses integers and this box.

## Verification in space and time

For a reference of spatial degree \(m\) and temporal degree \(p\), \(R\) has spatial degree at most \(5m\) and temporal degree at most \(5p\). The 51-point Gauss–Legendre rule exactly integrates each squared Fourier amplitude of this residual. Cauchy–Schwarz bounds its time integral by its root mean square times the interval length. The same degree argument applies to the scalar defect. These computations include every frequency produced by the nonlinear terms.

The fast checker uses radix-two binary64 transforms with a normwise enclosure. Arb encloses the temporal weights, Chebyshev values and derivatives. Each tabulated twiddle has certified complex error below \(2^{-51}\). In IEEE binary64 round-to-nearest arithmetic, writing \(u=2^{-52}\), one butterfly differs from its exact operation by at most \(\sqrt{2}(16u+2^{-51})\) times the Euclidean input norm, with gradual-underflow errors accounted for by an additive guard. This follows by applying the two-real-product componentwise error bound to the twiddle product and the real addition bounds to the sum and difference. Multiplication by an exact twiddle is isometric. Composing at most seventeen stages gives a relative normalized transform error below \(2\times10^{-13}\). Indexed Fourier differentiation occurs before the spatial transform. Multiplication of physical vectors represented with normalized \(L^2\) error allowances \(E_a,E_b\) adds at most
\[
  \|a\|_\infty E_b+\|b\|_\infty E_a+\sqrt N E_aE_b
\]
to the product error before operation rounding. Zero padding with \(N>10m\) computes every coefficient of the exact products. At each Gauss node the implementation propagates a total Fourier \(\ell^2\) radius for the scaled defect \(h R\). To pass from its Euclidean allowance to a weighted Fourier sum, the checker multiplies by the Euclidean norm of the requested frequency weights. Nonnegative reductions have slack \(1+10^{-9}\) for at most 131072 terms and absolute guards \(10^{-250}\). The proof applies to standard finite IEEE binary64 operations with round-to-nearest, gradual underflow and without unsafe fast-math reassociation.

The independent Arb implementation multiplies complex ball Laurent polynomials, applies the primitive coefficient by coefficient, integrates the exact squared degree at Gauss nodes, and rounds its final bounds upward to integers. Reference results are provided for completed intervals and the program can replay all 227 using Arb. The log-scale certificate uses the fast method. The two height-related scalar components stored in the reference, including the center, have no comparable bound here.

## Linearization of this reference

Write \(\beta_j=\max(1,h j^4)\). In the time-supremum Fourier norm \(\sum_j\beta_j\sup_\tau |u_j|\), the diagonal biharmonic Duhamel operator has norm at most \(h\) from the unweighted norm. Integer convolution bounds the four blocks of the derivative of the nonlinear term, composed with this Duhamel operator, at the stated reference. The cutoffs for the low block vary from 25 to 2798. Across all 227 intervals the high-from-high block has norm at most 0.340265. The low-from-high and high-from-low bounds are 0.251553 and 0.254059. On each interval the feedback after eliminating the high block has norm at most 0.094131. The code bounds the infinite tail by a decreasing rational majorant. These norms apply at the specified path. The signed low-mode evolution and the change of the derivative across a nonlinear error neighborhood still require estimates.

For two small terminal projections, a separate interval calculation encloses the spectral norm of the time-ordered fundamental matrix on the chosen low modes. On the final four intervals, the \(|k|\le4\) fundamental matrix has norm between 1.004802 and 1.004805. On the last interval, the \(|k|\le8\) norm is between 1.023849 and 1.023852. Each calculation evaluates its own nonautonomous finite Galerkin matrix by Arb. The proposed Chebyshev matrix solution is dyadic. Exact-degree quadrature bounds its matrix defect. A Frobenius Grönwall bound controls the difference from the true finite propagator and interval inequalities enclose the singular norm. The finite projections omit coupling through the remaining modes.

## Replaying the archive

The original archive SHA-256 is `5214b90ff6d55b3d61fa6b2bbf5598cd3625f5f249a982c58680560b8da0cb62`. The 681 arrays also have individual SHA-256 values, independent of ZIP compression versions. The published ASCII pieces are at most 60000 bytes. The delivery index includes their lengths, file paths and SHA-256 values, together with the hash of each reconstructed logical file. The coefficient index records the SHA-256 of every raw array.

With Python 3.12 and the packages in `requirements.txt`, run the commands below in this directory.

```text
python -m pip install -r requirements.txt
python verify.py
python verify.py --recompute
python verify.py --arb
```

The first command after installation checks the stored records and reconstructs all coefficient arrays. The second reruns the whole binary64 enclosure, exact jump calculation, infinite-tail block bounds and the two finite propagators in sequence. The third runs the independent Arb residual calculation over all slabs. The two residual checkers save completed slabs and resume after interruption. The output directory defaults to `replay`. The full Arb run takes substantially longer than the binary64 enclosure.

