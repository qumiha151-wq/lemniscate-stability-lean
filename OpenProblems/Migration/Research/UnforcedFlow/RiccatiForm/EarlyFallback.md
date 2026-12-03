# A spectral bound from curvature alone on 98 time intervals

The migrating curve admits a second comparison using only the measured curvature and curvature derivative on 49 of the 227 reference slabs. Every reference slab has two time subdivisions. The bounds below apply to arbitrary smooth periodic variations on the restarted flows, including the family with a positive penalty up to $2^{-66}$.

For normalized trial curvature $K$ and derivative $W$, the periodic square completion with coefficient $7/4$ bounds the normal Jacobi quadratic form by the integral of $[(29/16)K^4+W^2/2]z^2$. On row $i$ bound the bracket by $B_i=(29/16)(V_i+d_i)^4+(W_i+e_i)^2/2$, using the dyadic upper enclosures of the reference and the two perturbations. In time units of the original row let $u_i=1.005h_i r_i^4$. Replacing the original exponent by $u_i\max(1,B_i)$ adds at most $\delta_i=u_i\max(0,B_i-1)$. For the penalized equation the estimate is still valid: if the clock conversion is $c$, the additional native rate is $p\ge0$, and $c(1+p)\le1.005$, then $c(\max(1,B_i)+p)\le1.005\max(1,B_i)$. [Integral square completion](../../../Migration/NormalJacobiEnergy.lean) · [Curvature and timing inputs](README.md) · [Penalty and clock comparison](../../../../PenalizedMigration/Research/ExplicitPenalty/README.md)

| Reference slabs, indexed from zero | Time subdivisions | Upper bound for $\sum\delta_i$ | Upper bound for $\exp(\sum\delta_i)$ |
| --- | ---: | ---: | ---: |
| 0 through 45 | 92 | 4.515553 | 100 |
| 0 through 45, 219, 220 and 223 | 98 | 5.254375 | 214 |

The Lean kernel bounds each $\delta_i$ using integer division with upward rounding to $10^{-6}$. It checks both row lists, both sums and the universal exponential estimate $\exp(128x)\le(1-x)^{-128}$ for $x<1$. A segment of the propagation spends at most the full sum because every $\delta_i$ is nonnegative. Every time-integrated source in the Jacobi and smoothing estimates therefore gains a factor at most 214. The recovery of curvature, phase and position uses positive sums of those estimates and nonnegative reference terms. Multiplication by 214 bounds all of them. The recorded windows and the geometric enclosures used for the source and the smoothing operator still apply. [Finite and real Lean bounds](../../../Migration/RiccatiEarlyFallback.lean) · [Comparison on the complete evolution](../UnforcedTube.md)

The three curvature, gradient and log-length bootstrap ratios of the positive-penalty comparison are bounded by $0.430$, $0.820$ and $0.000070$ after this multiplication. They all stay strictly below one. Taking the rational upper bound $8/5$ on the penalty source multiplier, the same computation gives a lower bound on the final separation from the entire initial curve,

$$
\frac{232335145964438823-221498412084000001}{10^{18}}
-214\frac85\frac{6941009449}{10^{18}}
=0.0108343572788034844.
$$

The free curve and every curve in the indicated penalty range therefore still migrate under these estimates. The first 46 reference slabs alone account for 126,746,624 of the 225,812,480 time–space nodes in the original ideal Riccati field calculation, counted as $n_x(n_t+1)$ on each original slab. This alternative removes that part of the original spectral calculation. Source, curvature and endpoint enclosures continue to use their separate certificates. The Lean result on this page covers the real envelope and its finite cumulative cost. [Independent source multipliers and ratios](../../../../PenalizedMigration/Research/ExplicitPenalty/independent_result.json) · [Kernel verification](EarlyVerification.json)
