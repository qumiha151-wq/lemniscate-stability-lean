# Normal energy under the length penalty

Let γ be a smooth regular closed immersion, let s denote arclength, and let z be a smooth periodic normal variation. Write k for signed curvature and μ for the length penalty. The additional Jacobi term is μ(zₛₛ + k²z). The variation of the physical measure contributes −μk²z²/2 to the local rate of half the squared normal energy.

`PenalizedMigration.JacobiPenalty.physical_increment` proves the following spatial integral identity for the sum of those two contributions, using the speed of the actual material parametrization as the density of ds.

$$\int [\mu z(z_{ss}+k^2z)-\mu k^2 z^2/2] \,ds
=\mu\int [k^2 z^2/2-z_s^2] \,ds.$$

The boundary term is the difference of the periodic flux μzzₛ at the two parameter endpoints. If μ ≥ 0 and |k| ≤ K, `physical_upper` bounds the contribution by $(\mu K^2/2)\int z^2\,ds$. The theorem estimates the spatial quadratic form for a given variation. To use it for a penalized flow one still needs the time-evolution identity, the curvature enclosure along that flow, and bounds for the free-flow part.

The source is `PenalizedMigration/JacobiPenalty.lean`. `JacobiPenaltyKernel.json` records the compiler output and hashes of the source and the imported root module.
