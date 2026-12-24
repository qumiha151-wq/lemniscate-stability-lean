# Whole-curve migration for every positive length penalty

[Analytic proof for an embedded start](PenalizedMigration/Carrier/EmbeddedPenalty.lean) · [Guide](Research/EmbeddedPenalty/README.zh.md) · [Lean audit](Research/EmbeddedPenalty/verification.json)

Fix a gap ratio and a finite upper bound on the penalty. One smooth embedded initial loop and one time work for all nonnegative coefficients up to this bound. The orientation can be chosen in advance. The theorem also gives a range of admissible lengths with observation time proportional to the fourth power of length.

## Independent zero-turning construction

[Full proof using standard Lean axioms](KernelReplay/Penalized.lean) · [Reproduction](KernelReplay/README.zh.md). The finite verification is shared with the free reference orbit. Earlier files under Native document the original evaluation method.

[Open set of initial shapes](Native/PenalizedOpenVerified.lean) · [Geometric criterion and proof](Research/OpenMigration/MigrationOpen.tex) · [Verification instructions](Research/OpenMigration/README.zh.md)

A single neighbourhood in the $C^4$ topology on smooth periodic maps works for every bounded range of length penalties. For each such range, one scale cutoff works for every shape in the neighbourhood. The separate [free-flow statement](../Migration/Native/FreeOpenVerified.lean) uses the original scale. Both results use the same free trajectory as the theorem below.

[Unconditional theorem](Native/PenalizedVerified.lean) · [Verification instructions](Native/README.zh.md)

The proof for every positive penalty uses one verified free trajectory. Its 454 intervals contribute 908 native decisions. The perturbation and scaling argument below uses only standard axioms. The final theorem constructs a smooth purely normal motion on a closed time interval containing the crossing in its interior.

## Embedded initial curves

[Equivalence theorem](PenalizedMigration/Carrier/FreeEquivalence.lean) · [Proof and scope](Research/FreeToPenalty/README.zh.md)

For each fixed nonnegative gap ratio, one strict example with an embedded start for the free flow is equivalent to a common crossing for a bounded interval of nonnegative penalties. This uses [stability for every winding number](PenalizedMigration/Carrier/FreePersistence.lean). The [embedded free examples](../Migration/Migration/Carrier/WeightedOval/EmbeddedMigration.lean) now give this hypothesis for every ratio.

## Perturb one free orbit, then rescale

[Proof in Chinese](Research/ParameterTransfer.zh.md) · [Precise motion law](PenalizedMigration/ChargeProof.lean) · [Uniform scale window](PenalizedMigration/ChargeFinal.lean) · [Axiom audit](Research/ParameterVerification.json)

For a free trajectory with a regular periodic angle on a finite normalized interval, suppose the initial image is strictly above a line and the terminal image is strictly below it. Write $r$ for the constant initial speed on a parameter circle of length $2\pi$. The same initial shape, scaled by $c>0$, has a purely normal length-penalized evolution with a strict crossing whenever $|\lambda|(cr)^2<\epsilon$ for some $\epsilon>0$ depending on that trajectory. Thus any prescribed positive penalty is allowed. The proof constructs the motion up to and beyond the crossing. It also recovers the one-sided equation at the initial time.

The crucial estimate conjugates the linearized integral operator by an exponential time weight. This gives a smooth inverse on its open image over the **whole prescribed interval**. The proof needs one free witness and no penalty-specific numerical trajectory. The exact dyadic scale below belongs to a separate, quantitative argument.

From this directory, run `lake build PenalizedMigration.ChargeAudit` with Lean 4.33.1. This checks the analytic implication. It shares the free orbit and the scalar characteristic lemmas with the sibling projects. The two inputs to `all_penalties` are precisely the chain and the endpoint test for the free witness. The proof of this implication does not import any native computation.

## Earlier quantitative example

For each $\lambda>0$ there is a smooth regular closed immersed planar curve initially in $\{y>0\}$ whose length-penalized elastic flow lies entirely in $\{y<0\}$ at a positive time. Here the energy is $\frac12\int k^2\,ds+\lambda L$. A constant rescaling of time and of the penalty converts the statement to the convention with bending energy $\int k^2\,ds$. This is the closed-curve version of Huisken's original question, as distinguished in Section 1.2 of Miura and Wheeler. The proof uses the strictly migrating **free** elastic flow as its input. [Free-flow example and full comparison](../Migration/Research/UnforcedFlow/CertifiedMigration.md) · [Miura and Wheeler](https://arxiv.org/html/2404.12619v3#S1.SS2) · [Earlier open-curve result](https://doi.org/10.1093/imrn/rnaf148)

The free example itself works for all $0\le\mu\le 2^{-66}$. For a prescribed $\lambda>0$, apply the rigid motion in the free certificate and scale the resulting initial immersion by $2^{-33}/\sqrt{\lambda}$. Two rational replays bound the added terms in all 454 comparison intervals. One gives a separation of at least $0.010836722774823703$ at $\mu=2^{-66}$ before that last dilation. The corresponding separation for $\lambda$ is multiplied by the same spatial scale. [Explicit construction, analytic estimates and two replays](Research/ExplicitPenalty/README.md)

## A short energy proof at a common normalized time

[Analytic transfer](Research/AngleEnergy/PenaltyTransfer.md) · [Lean comparison](PenalizedMigration/EnergyPersistence.lean) · [Physical theorem](PenalizedMigration/EnergyGlobal.lean)

The transfer works for every strict free crossing. An angle energy controls the height of the entire immersion over one finite interval. This removes the need for penalty-specific numerical comparison or an assumed convergence in the penalty parameter. Lean verifies the stability estimate, physical dissipation, clock range and dilation. The formal statement takes the free crossing and global smooth solutions with a change to uniform labels as inputs. The two physical observation times may differ. The separate explicit computation above gives a concrete penalty threshold.

## Earlier argument at a fixed physical time

Apply the rigid motion from the free-flow certificate. Let $X$ be its solution and $T$ its certified positive observation time. Its initial height is bounded below by $9/40-0.221498412084000001>0$. The entire image at $T$ is at height at most $9/40-0.232335145964438823+0.000000006941009449<-0.007$. Use exactly this initial immersion for all sufficiently small parameters $\mu$ in the normal-velocity law
$$
V_\mu=-k_{ss}-k^3/2+\mu k .
$$
For a sufficiently small positive $\mu$, the terminal curve at this same $T$, after reparametrization, is uniformly within $0.003$ of $X(T)$. In particular, both strict half-plane conditions hold.

Here is the dependence on $\mu$ used in this step. Over a short segment of the regular reference flow, write nearby *parametrized* immersions, modulo a diffeomorphism of the parameter circle near the identity, as $Y=X+hN_X$. The projection along each material chart is available on the parameter circle even if the planar immersion has a self-intersection. The geometric evolution is equivalent to the scalar equation obtained by taking the normal component against $N_Y$ and dividing by $\langle N_X,N_Y\rangle$, which stays positive for small $h$ in $C^1$. The leading term is $-|Y_u|^{-4}\partial_u^4h$. Indeed the coefficient of $h_{uuuu}$ in $k_{ss}(Y)$ is $\langle N_X,N_Y\rangle |Y_u|^{-4}$. The remaining terms are smooth in $\mu,u,t,h,h_u,h_{uu},h_{uuu}$ on this chart, and $\mu k$ has order two.

In parabolic Hölder spaces on a periodic parameter circle the derivative of the initial-value map in $h$ at the reference graph is a uniformly parabolic fourth-order operator together with its initial trace. Its linear initial-value problem is invertible on a sufficiently short interval. The inverse function theorem with $\mu$ as an extra real argument gives continuous dependence on both $\mu$ and the incoming graph. Equivalently one can use the inverse-function proof in parabolic Sobolev spaces of sufficiently high order and embed the solutions into continuous functions. The parameter enters as a smooth lower-order term, so the same isomorphism in the unknown graph applies. A finite succession of such neighborhoods covers the fixed compact reference time interval $[0,T]$. The output trace of each interval supplies the next initial graph. This gives continuity at the common target time, where the uniform error can be made smaller than $0.003$. Global smooth existence for each positive constant parameter also holds for smooth closed curves. [Quasilinear parabolic theory on closed manifolds](https://arxiv.org/abs/1010.0733) · [Special parabolic gauge and closed-curve existence](https://arxiv.org/abs/2009.12870)

To obtain matched pure-normal material labels, integrate the scalar reparametrization ODE that cancels the tangential velocity of each graph solution, with the same identity map at the initial time. The tangential velocity and speed vary continuously in the parameter in sufficiently high spatial norms, and speed has a positive lower bound along the reference time interval. Continuous dependence for this ordinary differential equation therefore gives the same terminal convergence in the pure normal gauges used by the Lean statement.

## Scaling to the prescribed coefficient

Fix one of the positive parameters $\mu$ just obtained and let $X_\mu$ be its flow. For $r>0$ put $Y(t,u)=rX_\mu(t/r^4,u)$. Its normal velocity is multiplied by $r^{-3}$, its curvature by $r^{-1}$, and its second arclength curvature derivative by $r^{-3}$. Consequently
$$
 V_Y=-k_{ss}(Y)-k(Y)^3/2+(\mu/r^2)k(Y).
$$
Choosing $r=\sqrt{\mu/\lambda}$ gives the prescribed $\lambda$. Positive spatial dilation preserves the strict height signs, and the new observation time is $r^4 T>0$. The continuity argument selects a positive reference penalty. The separate interval proof also permits the explicit choice $\mu=2^{-66}$.

## Lean verification

This folder is a separate Lake project. It uses the neighboring LengthGrowth project's material-coordinate definitions of an immersion, arclength force, and dilation. The Lean file defines the positive-penalty equation, derives its exact scaling on actual parametrized flows, and proves the full two-image transfer for a family satisfying finite-time continuous dependence. The parabolic continuity argument above and the free-flow certificate supply its analytic hypotheses in the mathematical proof. [Lean theorem](PenalizedMigration.lean)

From this directory run

~~~
lake build
~~~
