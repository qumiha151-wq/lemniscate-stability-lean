# The common reference clock and the physical Jacobi integral

Let $\theta(\xi)$ be the physical time corresponding to reference parameter $\xi$, and let $E_r(t)=\tfrac12\int Z_r(t)^2\,dl$ denote the true normal-variation energy of launch $r$. On a geometric observation of the true solution, the physical derivative is its reduced quadratic form $Q_r(t)$. The time-dependent length scale of that same observed member is $R_r(t)=L_r(t)/(2\pi)$.

On a row with spectral fourth root $c$, assume the actual inequalities

$$
Q_r(t)\le2c^4 R_r(t)^{-4}E_r(t),\qquad
0\le\theta'(\xi)\le 1.005 R_r(t)^4,\qquad t=\theta(\xi).
$$

The chain rule gives $\partial_\xi E_r(\theta(\xi))=\theta'(\xi)Q_r(\theta(\xi))$. Multiplying the two estimates at the same observation cancels the radius factor. The resulting bound $2(1.005)c^4E_r(\theta(\xi))$ can be integrated in the reference parameter, including when the radius varies across the slab. The reference knot width $h$ therefore gives the certified dose $1.005hc^4$.

The quantity transferred along the reference knots is

$$
x(b)=\int_{r_0}^{b}\Bigl(\frac1{2\pi}\int
Z_r(\theta(b))^2\,dl\Bigr)^{1/2}dr.
$$

The physical speed, curvature, curvature derivative, period and arclength measure in the formalization all come from the same family of immersed positions. Each launch created within a row is charged its norm at its own physical time $\theta(r)$. The resulting growth inequality is applied to every row by the cumulative theorems. Given geometric observations realizing the row hypotheses, the original 454-row certificate bounds the terminal $x$ by $14408756135625479947076721029757/10^{40}$.

The geometric hypotheses include local smooth solution families, the actual spectral estimate and clock comparison at each interior observation, endpoint continuity of energy, integrability of the launch norms, and the integrated source bound. Their realization by the particular numerical trajectory is a further part of the end-to-end proof.

The theorem `clockedLaunch_terminal_with_excess` also permits a nonnegative multiplier on each row's normalized spectral rate. A cumulative upper on the added doses multiplies the original terminal norm bound by the exponential of that upper.

The theorem `clockedLaunch_mixed_terminal` applies the actual fallback potential envelope to the 98 selected rows and the original spectral rate to the other 356. Lean checks the 98 selected row pairs against the published mixed list, accumulates the additional doses, and proves a strict upper of 214 times the original terminal norm bound for a family realizing this mixed set of geometric bounds.

## The individual solution's angular heat equation

Suppose the physical normal velocity is $-F$ and write $\Lambda=\langle X_t,T\rangle$ for the actual tangential velocity in the chosen material coordinate. The launch variation still means the derivative at fixed physical time. The theorem `launchNormal_gauged_hasDerivAt` gives $Z_t=-J_kZ+\Lambda D_sZ$ directly from the two-parameter family. The tangential component of the launch variation cancels on differentiating the moving normal frame.

On a fixed member, suppose the angular material label $x$ has spatial speed $R>0$ at the observation and its individual clock satisfies $dt/d\tau=R^4$. Define $v=Rk$, $w=\partial_xv$, $j=\partial_x^2v$ and $U=R^3\Lambda$. Then `angular_heat_hasDerivAt` yields

$$
Z_\tau=-Z_{xxxx}-\tfrac52v^2 Z_{xx}+(U-5vw)Z_x-
 (3w^2+4vj+\tfrac32v^4)Z.
$$

All four spatial derivatives here are derivatives in that angular label. This statement gives the evolution equation used by the smoothing estimate. Its application to a specific numerical solution requires that solution's uniform angular chart, its clock and quantitative bounds for the coefficients and initial variation.
