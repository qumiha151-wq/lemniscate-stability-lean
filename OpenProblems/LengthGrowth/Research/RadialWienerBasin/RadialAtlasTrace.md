# Polar coordinates with the original initial labels

Let \(X(t,u)\) be a forward smooth periodic immersion and write \([z,w]=\operatorname{Im}(\overline z w)\). Fix a closed time interval \(0\le t\le S\). Assume \(X\ne0\) and \([X,X_u]>0\) everywhere on it. Prescribe a smooth initial angle lift \(\phi\) and its positive increment \(A\) under the material period \(P\). Then there is a single real angle \(\theta(t,u)\) satisfying \(\theta(0,u)=\phi(u)\) at every material label,

\[
 X=|X|e^{i\theta},\qquad
 \theta(t,u+P)=\theta(t,u)+A,\qquad
 \theta_u=\frac{[X,X_u]}{|X|^2}.
\]

The angle and its spatial inverse \(g\) are continuous on the closed slab and jointly smooth in the open time interval. At every slice, the angle is a smooth increasing diffeomorphism of the real line. The same conclusion holds on the entire nonnegative half-line if the two positivity conditions hold there. The corresponding Lean entries are material_slab_atlas and material_halfline_atlas in LengthGrowth.RadialWiener.

The geometric construction freezes the curve at the endpoints, then lifts its normalized position from the contractible time–label plane to the exponential covering of the unit circle. Uniqueness of lifts preserves the entire prescribed initial function and its period increment. Smooth local arguments give interior smoothness. Positive spatial derivative and positive increment make the lifted angle invertible on each full line. Monotonicity bounds its inverse between two nearby labels and gives joint continuity up to the time boundary.

Let \(r(t,y)=|X(t,g(t,y))|\). The theorem closed_radial_trace proves joint continuity of \(r,r_y,r_{yy},r_{yyy}\) up to both endpoints using the three continuous spatial jets of the physical immersion. In particular it applies at time zero without any assumption on the time derivative there. The proof differentiates the displayed angle identity and the inverse relation \(g_y=1/(\theta_u\circ g)\). The general Lean lemmas regularJets.outer, regularJets.relabel, and regularJets.inverse propagate finite spatial regularity under these operations. The denominator bounds are pointwise consequences of the two strict positivity hypotheses.

This result supplies the geometric initial trace needed by initial_slope_trace_from_three_jets when a physical slab is put into normalized coordinates. Propagation of material transversality from the initial Wiener norm, and removal of the preceding-chart assumption in first_chart_loss_excluded, require a further argument.
