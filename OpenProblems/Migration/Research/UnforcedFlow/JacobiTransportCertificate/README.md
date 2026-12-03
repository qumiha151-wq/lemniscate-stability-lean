# The 454-interval Jacobi growth calculation

Let $x_i$ be the physical $L^2(ds/(2\pi))$ length of the family of normal variations at node $i$, with $x_0=0$. If interval $i$ has normalized width $h_i$, certified spectral fourth root $r_i$, and integrated source bound $a_i$, the growth estimate to be supplied by the flow analysis is

$$
x_{i+1}\le (x_i+a_i)e^{u_i},\qquad
u_i=(1005/1000)h_i r_i^4 .
$$

The conditional Lean theorem `MigrationGeometry.JacobiTransport.certified_terminal` applies to every real sequence satisfying those inequalities. It proves

$$
x_{454}\le \frac{14408756135625479947076721029757}{10^{40}}
=0.0000000014408756135625479947076721029757 .
$$

The theorem `certified_prefix` gives the corresponding bound at every intermediate node. The Lean kernel checks all 454 integer comparisons and all 454 strict bounds $u_i<6/25$. The proof uses $1-y\le e^{-y}$ with $y=u_i/64$, so $e^{u_i}\le (1-u_i/64)^{-64}$. The generator charges the load once per original interval. It rounds each resulting upper endpoint upward to a multiple of $10^{-40}$, retaining the inherited error at every subsequent step.

The four original JSON files are losslessly stored in `inputs/original-*.b64`. The standard-library generator verifies each file's SHA-256 digest, reconstructs the rational widths from consecutive knots and exact subinterval fractions, and verifies the interval, source and spectral row indices. It takes the larger of the exact printed decimal source and its exact binary64 reading. This covers both representations of the source exported by the numerical code.

From the Migration Lake project root, these commands regenerate the compiled input and check the theorem.

~~~sh
python Research/UnforcedFlow/JacobiTransportCertificate/generate.py --output Migration/JacobiTransportCertified.lean
lake build Migration.JacobiTransportCertified
~~~

Adding `--check` to the first command compares the generated Lean file byte-for-byte with the existing source. The PDE derivation of the one-step estimate, the spectral and source bounds and the simultaneous geometric comparison use the separate migration analysis. This certificate verifies the scalar growth accumulation conditional on those inputs.
