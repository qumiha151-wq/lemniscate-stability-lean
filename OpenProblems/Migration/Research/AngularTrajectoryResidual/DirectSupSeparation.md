# Separation from integrated normal speed

Fix two physical times on a closed immersed flow and a height function $H$, such as the vertical coordinate. Suppose the early curve has height at most $h_0$. At the later physical time, compare the actual terminal curve with a reference whose entire image has height at least $h_1$.

Let $C(r,u)$ be a smooth family of terminal curves, where $r$ is the launch time and $u$ is a material coordinate. Its initial member must cover the actual terminal image, and its last member must satisfy the reference height bound. Choose a registration for which the derivative in launch time is $U(r,u)N(r,u)$, where $N$ is the unit normal. For any real linear height of operator norm at most one, define

$$
D = \int_a^b \sup_u |U(r,u)|\,dr.
$$

For every label, the distance between its two positions is at most $D$. Every point of the actual terminal curve therefore has height at least $h_1-D$. If $D<h_1-h_0$, the line of height $(h_0+h_1-D)/2$ strictly separates the complete early and late images. The calculation uses the speed of the registered family at fixed terminal time. The result applies to immersed curves with arbitrary covering multiplicity and uses no curvature estimate.

The Lean theorem `normalSup_separates_timeSlices` uses the supremum over one material period and proves its continuity in launch time. The theorem `piecewise_normalSup_separates` allows each launch interval to have its own normal registration, period and integrable envelope $B_j(r)$. For each fixed label, the speed inequality may hold almost everywhere in launch time. At each join only inclusion of the relevant images is required. The sufficient bound becomes

$$
\sum_j\int_{r_j}^{r_{j+1}} B_j(r)\,dr < h_1-h_0 .
$$

To obtain a migrating solution from a numerical trajectory, one must exhibit a family of genuine solutions restarted from the reference, compare them at a common physical terminal time, and verify both endpoint height bounds and the integrated speed inequality for that family. These are inputs to the geometric theorem. Its proof and the cumulative axiom check are in `Migration/NormalPathSupLine.lean` and `Research/AngularTrajectoryResidual/KernelNormalSupLine.json`.
