# Physical-time Jacobi transport for a family of solutions

Write $X(r,t,u)$ for the position of the solution launched at parameter $r$, observed at physical time $t$ and material label $u$. The hypotheses include joint smoothness of this position on an open rectangle and the normal material evolution $X_t=-FN$ of the launched solutions used to evaluate the reduced form. The normal launch variation is $z=\langle X_r,N\rangle$ and its energy is $E_r(t)=\tfrac12\int z^2\,ds$.

At a fixed observation time, choose material labels on the nearby launches so that the launch derivative of the observation slice is $ZN$. Hold these labels fixed in physical time along each launched trajectory. The theorem `launchNormal_physical_hasDerivAt` differentiates the physical evolution in the launch parameter, commutes the two actual partial derivatives, and projects onto the unit normal. The resulting equation $z_t=-\delta F[Z]$ uses the position-derived fourth-order variation in `GeometricForceVariation`. In `physicalLaunchEnergy_hasDerivAt`, the metric evolves by $\partial_t ds=kF\,ds$. Consequently the derivative of the half squared norm is the integral of `NormalJacobi.reducedForm`.

A different material relabeling can be used at each observation time. For each such comparison its label map $\phi(r,u)$ stays fixed in physical time and equals the identity on the central launch used to measure $E_r$. Differentiating a relabeled position adds $(\partial_r\phi)X_u$ to its launch derivative. The vector $X_u$ is tangent, so the normal component and the arclength energy on that central launch agree throughout the comparison. The theorem `physicalLaunchEnergy_relabel_hasDerivAt` transfers the differentiated energy back to the original labels.

At a restart, a reference trace can have both a moving physical time $\theta(r)$ and a moving material label $\phi(r)$. If its actual position derivative is $V$, the theorem `launchNormal_restart` gives

$$
z=\langle V,N\rangle+\theta'(r)F.
$$

The added tangential velocity of the label contributes zero to this formula. The forward physical derivative at the restart point suffices. A smooth local extension supplies ordinary partial derivatives at the boundary. The equation of motion is used only on the forward side there.

The theorem `physicalLaunchNorm_growth` accepts a normally registered observation chart at each interior time of a closed slab and a spectral bound on the integral of the geometric reduced form, $E_r'(t)\le 2K E_r(t)$. An integrating factor gives

$$
\|z(b)\|_{L^2(ds_b)}\le e^{K(b-a)}\|z(a)\|_{L^2(ds_a)}.
$$

The observation rectangles may shrink toward the moving launch diagonal. Continuity of the original energy at the slab endpoints and across the closed slab suffices. The statement includes vanishing initial norm. Applying it to a particular computed trajectory requires supplying its smooth two-parameter solution family, its registration charts and its spectral estimates. The clock derivative in the restart identity and the width in the exponential are in physical time.

The theorem `physicalJacobiSlab_recurrence` integrates this bound over the launch parameters. The older launches accrue growth from the start $a$ of the physical slab, and the newer launches accrue growth from their respective restart times $\theta(r)\in[a,b]$. For $K\ge0$, both factors are bounded above by $e^{K(b-a)}$. If the integral of the newly launched norms at their own restart times is bounded by $q$, the integral of all launched norms at $b$ is at most $(x+q)e^{K(b-a)}$, where $x$ is the integral of the older norms at $a$. This is the real recurrence used by the existing certified transport rows.
