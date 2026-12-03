# Independent whole-circle endpoint integration

Direct integration of both corrected Fourier angle polynomials puts the highest initial point at or below $0.221511600508519392$ and the lowest point of the terminal reference at or above $0.232167860969107647$. Combining these enclosures with the verified uniform displacement of the true free elastic flow gives a true terminal minimum at or above $0.232167854028098198$. Its separation from the initial maximum is at least $0.010656253519578806$. Both complete curves are strictly separated by $y=9/40$. This calculation shares the physical center, radius, and true-flow displacement enclosures with the main proof. It recomputes both complete endpoint profiles from the two archived layers, independently of the original height transfer and primitive integration. [Computed physical bounds](comparison_with_frozen_dd.json) · [Free elastic migration](../CertifiedMigration.md)

At 131072 equispaced points, an Arb inverse discrete Fourier transform encloses the exact trigonometric polynomial $\theta$. For each point the input coefficient is formed by adding the two exact dyadic numbers in interval arithmetic. The vertical tangent component $f=\sin\theta$ is integrated by composite Simpson quadrature on 65536 cells of width $h$. From Fourier coefficients obtain $t_j\ge\|\theta^{(j)}\|_\infty$ for $1\le j\le4$. Every whole-cell prefix of the raw primitive has absolute error bounded by

$$E=\frac{2\pi h^4}{2880}\left(t_4+4t_1t_3+3t_2^2+6t_1^2t_2+t_1^4\right).$$

Subtracting the linear function $x\langle f\rangle$ closes the primitive. The raw prefix and the full-period quadrature each contribute at most $E$. Subtracting the spatial mean of this closed primitive contributes another $2E$ and the trapezoidal mean error $t_1 h^2/12$. The second derivative of the primitive has absolute value at most $t_1$. Convexity after adding a quadratic gives the error between a cell and its chord as at most $t_1 h^2 t(1-t)/2$ for fractional position $t\in[0,1]$. This pointwise estimate gives the stated trapezoidal mean error by integration, and a further $t_1h^2/8$ for transferring the node extrema to the whole circle. Thus the full profile cost is $4E+t_1h^2(1/12+1/8)$. The physical height equals the vertical center plus the reference scale times the zero-mean primitive. [Whole-circle code](integer_endpoint_profile.py) · [Physical combination](integer_endpoint_separation.py) · [Normalized enclosures and input hashes](integer_endpoint_profile.json)

The Migration Lean module verifies the signed Peano-kernel argument yielding $1/2880$, scaling to a physical cell, the composite prefix bound, the fourth derivative estimate for $\sin\theta$, the uniform chord and mean bounds, and the discrete error from closing and centering. The Fourier coefficients and numerical interval operations are checked by the external data programs. From the Migration project run `lake build Migration.SimpsonEndpoint`. [Lean module](../../../Migration/SimpsonEndpoint.lean) · [Axiom and source audit](Migration.SimpsonEndpoint.json)

With the dependencies from the parent project installed, choose the original authenticated full-data directory as `FROZEN`. These two commands reproduce the endpoint calculation. To use a new independently recomputed true-flow tube, supply its directory in the second command.

```sh
python integer_endpoint_profile.py FROZEN endpoint-profile.json
python integer_endpoint_separation.py FROZEN endpoint-profile.json endpoint-separation.json
```
