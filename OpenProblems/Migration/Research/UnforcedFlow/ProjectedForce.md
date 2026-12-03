# Normal force of the exactly closed angular reference

The reference tangent field is $T=e^{i\theta}$, its spatial mean is $g$, and the closed curve has derivative $\gamma_x=\rho(T-g)$. Subtracting this mean changes the metric and the normal elastic force. The change matters when the approximate angular trajectory is compared with true flows started at every time along the reference.

Write $v=\theta_x$, $w=v_x$, $j=w_x$ and $U$ for the reference tangential speed. Let $N_\gamma$ be the unit normal of the closed curve and $F_\gamma=k_{ss}+k^3/2$ its signed force in physical arclength. Lean proves that whenever $|g|\leq1/100$,

$$
\left|\rho^3 F_\gamma-(j+v^3/2)\langle iT,N_\gamma\rangle
       +U\langle T,N_\gamma\rangle\right|
\leq |g|\left(7|j|+16|vw|+12|v|^3+1.02|U|\right).
$$

The metric in this theorem is determined by the position derivative. The proof derives the signed curvature $v(1-\operatorname{Re}(\bar g T))/(\rho|T-g|^3)$ and differentiates twice in physical arclength. It also computes the two normal projections in the displayed inequality. The estimate covers the metric contribution to the source in the [whole-trajectory proof](CertifiedMigration.md). The angular equation residual contributes a further periodic primitive, which is bounded separately in the [trajectory comparison](UnforcedTube.md).

[Composed Lean theorem](../../Migration/ClosedReferenceDefect.lean) · [Curvature and arclength force](../../Migration/ClosedProjectionForce.lean) · [Four coefficient bounds](../../Migration/ProjectionCoefficients.lean) · [Physical normal projections and spatial derivatives](../../Migration/ProjectionCoefficientGeometry.lean)
