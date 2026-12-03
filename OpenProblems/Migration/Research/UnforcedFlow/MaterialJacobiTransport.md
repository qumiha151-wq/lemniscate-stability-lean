# Jacobi transport in arbitrary material labels

Let $X(r,t,u)$ be a smooth family of planar elastic-flow solutions. Keep the material label $u$ fixed in physical time, so that $X_t=-FN$. At a fixed observation time the launch derivative $X_r$ may have both a tangential component $A=\langle X_r,T\rangle$ and a normal component $Z=\langle X_r,N\rangle$. For the measured center launch, the nearby launch slices have a common material period. The true metric and Frenet frame are derived from $X$.

The identities in `MaterialVelocityFrame` give

$$
\partial_r ds=(D_sA-kZ)\,ds,\qquad
\partial_r k=D_s^2Z+k^2Z+A D_sk.
$$

For $F=D_s^2k+k^3/2$, the theorem `material_force_hasDerivAt` gives

$$
\partial_r F=J_k Z+A D_sF,\qquad
J_k Z=D_s^4Z+\tfrac52 k^2D_s^2Z+5k(D_sk)D_sZ
+\bigl(3(D_sk)^2+4kD_s^2k+\tfrac32 k^4\bigr)Z.
$$

Along each physical solution $\partial_tN=(D_sF)T$. Differentiation of $Z=\langle X_r,N\rangle$ in physical time therefore contributes $A D_sF$ from the moving frame and $-A D_sF$ from the normal component of $\partial_r X_t$. Their sum vanishes, giving $\partial_t Z=-J_k Z$ in `launchNormal_material_hasDerivAt`.

The theorem `physicalLaunchEnergy_material_hasDerivAt` differentiates the arclength energy $E_r(t)=\tfrac12\int Z^2\,ds$. Integration by parts on the arclength parametrization gives $E'_r(t)=\int \mathrm{reducedForm}(k,D_sk,Z,D_sZ,D_s^2Z)\,ds$, evaluated on the original material curve.

The theorem `materialJacobiSlab_recurrence` accepts the actual solution germs and a spectral inequality for their reduced form on the interior of each physical time slab. Each germ can occupy a different open rectangle of launch parameters and physical times. The energy is assumed continuous on the closed time slab. The exponential growth estimate and integration over the launch parameters yield the recurrence $(x+q)e^{K(b-a)}$, where $q$ bounds the integral of the newly launched normal norms. This version uses the original position, its partial derivatives and its common material period throughout. The numerical certificate must still supply the spectral bound and the integrated launch load for the specified solutions.
