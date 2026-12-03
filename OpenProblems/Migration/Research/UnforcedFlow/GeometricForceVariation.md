# Normal variation of the geometric elastic force

Fix a physical time and let a smooth family of closed immersed curves vary with parameter $r$. The material label need not be arclength. Assume that the variation of position is $Z N$, with $N$ the curve's actual unit normal, and write $D_s$ for differentiation in its actual arclength. The variation field $Z$ is automatically smooth and periodic on each slice because it is the normal component of the smooth position velocity.

For the signed curvature $k$ and elastic force $F=D_s^2k+k^3/2$, the pointwise Lean theorem `normalPath_force_hasDerivAt` proves the material derivative

$$
\partial_r F = D_s^4Z + \tfrac52 k^2 D_s^2 Z
 +5k(D_s k)D_s Z
 +\bigl(3(D_s k)^2+4k D_s^2 k+\tfrac32 k^4\bigr)Z .
$$

The proof differentiates the metric and Frenet identities of the position-defined immersion. The metric commutator contributes $kZ D_sf$ to $\partial_r(D_sf)$, and $\partial_r k=D_s^2Z+k^2Z$. Differentiating twice in arclength with this commutator gives the displayed coefficients.

The theorem `normalPath_force_pairing` identifies $-Z\partial_r F+kFZ^2/2$ with the existing `NormalJacobi.pairing`. The theorem `normalPath_integrated_reducedForm` integrates it against the arclength measure of the given immersion. Periodic integration by parts yields

$$
\int \left[-(D_s^2 Z)^2+\tfrac52 k^2(D_s Z)^2+
 7k(D_s k)Z D_s Z +\bigl((D_s k)^2/2-5k^4/4\bigr)Z^2\right]ds .
$$

These statements apply at each fixed physical time of a two-parameter comparison after normal registration in the variation parameter. To interpret this integral as the physical-time derivative of the Jacobi energy, the evolution of the comparison family and its time parametrization must also be established.
