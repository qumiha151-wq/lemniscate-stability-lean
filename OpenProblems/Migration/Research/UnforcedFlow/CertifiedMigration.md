# A migrating closed free elastic flow

There exists a smooth regular closed immersed curve in the open upper half-plane whose free elastic flow, at a positive time, lies entirely in the open lower half-plane. The result concerns the unconstrained planar elastic flow in Miura and Wheeler's question. The initial curve has rotation index zero.

Before a final rigid motion, the two slices satisfy the following bounds. All positions and the time are in physical units.

| Quantity | Certified bound |
| --- | ---: |
| Highest initial position in the vertical direction | at most 0.221498412084000001 |
| Lowest terminal position of the closed corrected reference | at least 0.232335145964438823 |
| Uniform terminal position error of the true flow after a reparametrization | at most 0.000000006941009449 |
| Separation of the true terminal minimum from the true initial maximum | at least 0.010836726939429374 |
| Terminal physical time | between 23.337304763904345168 and 23.798217297168895612 |

For the explicit initial angular polynomial \(\theta_0\) specified by the corrected endpoint data, write \(T_0=e^{i\theta_0}\), \(g_0=\langle T_0\rangle\), and let \(D\) take the zero-mean periodic primitive after removal of the zero Fourier mode. In complex coordinates the initial curve is \(Y_0=8DT_0\). Its derivative is \(8(T_0-g_0)\) and \(|g_0|<3.076\times10^{-33}\), so it is smooth, regular and closed. The tangent winds zero times since \(T_0-g_0\) is connected through nonvanishing fields to \(T_0\) and \(\theta_0\) is periodic. A comparison to the known exactly closed seed bounds the change of initial maximum by \(16\times3.076\times10^{-33}\). A separate computation directly on the initial polynomial gives an upper bound of 0.221528, sufficient for the same separation.

Let \(X(t)\) be the true free elastic flow starting at this projected initial curve. On 454 successive time intervals, the residual of a continuously stitched Fourier–Chebyshev reference is transported by a family of unforced flows restarted at all earlier times. The normal variations solve the homogeneous Jacobi equation. A curvature and curvature-gradient bound justifies an upper growth rate for its physical \(L^2\) norm. Local fourth-order smoothing bounds three derivatives, including the effect of reference defects arbitrarily close to the observation time. After conversion back to a common uniform arclength coordinate all 454 comparisons lie strictly inside their assumed component bounds. The largest fractions used are below 0.001255 for curvature, 0.002394 for curvature gradient, and 0.000000202 for the log-length allowance. The analytic inequalities, including the change of parameter and the interface argument, are derived in UnforcedTube.md.

At the terminal time, parametrize the restarted curves horizontally in their starting-time variable. The integral of the supremum norm of their normal variation bounds the distance of corresponding positions by 0.000000006941009449. Subtracting it from the terminal reference minimum gives the stated strict separation. The horizontal line \(y=9/40\) lies between the two images. The rigid motion \((x,y)\mapsto(-x,9/40-y)\) places the initial curve in the upper half-plane and its evolved image in the lower half-plane. Free elastic flow commutes with this motion.

The proof combines the written geometric estimates with reproducible numerical certificates. The source-only driver rebuilds the witnesses from the published angular path and seed. The full-data archive additionally preserves the precise original dyadic witnesses. Generic Lean results in the migration project cover specified geometric and terminal-comparison lemmas; the continuum numerical enclosures and the full analytic argument here are external to the Lean kernel.
