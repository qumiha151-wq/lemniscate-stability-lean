# Polynomial curvature relations with zeros in the leading coefficient

Let $L>0$ be a period of the arclength parametrization of a smooth closed immersed free-elastic similarity profile. Let $C,A_0,\dots,A_{n-1}$ be entire functions with $n\ge1$. Assume the signed curvature satisfies
\[
 C(s)k(s)^n+\sum_{j<n} A_j(s)k(s)^j=0
\]
on real arclengths accumulating at a finite point. Suppose that for every complex $z$ there is some integer $m$ with $C(z+mL)\ne0$. Then the actual profile is a covered circle. In particular a leading coefficient with finitely many zeros is allowed, and all coefficient functions can have arbitrary growth. [Period-shift and finite-zero theorems](../../SolitonClassification/PeriodicLeadingCircle.lean)

The curvature is real analytic by local holomorphic existence for the stress ODE. Hence the relation holds for all real arclengths. Translating its coefficients by $mL$ gives another relation for the same curvature. Each relation continues to every complex stress solution disk from the specified initial state. At any point where its leading coefficient is nonzero, division gives a monic equation nearby. The usual root bound is locally uniform because its coefficients are continuous. On any compact disk a finite selection of these neighborhoods furnishes a uniform bound at every point, for all stress solutions from the initial state. The complex continuation and entire-curvature rigidity proofs then apply. More generally the sufficient condition is any family of entire-coefficient polynomial relations for the same real curvature such that at each complex arclength some relation has nonzero leading coefficient. Degrees and coefficient functions may vary throughout the family. [Local equations and compact bound](../../SolitonClassification/ComplexStressLeadingCharts.lean) · [Entire-curvature proof](../../SolitonClassification/EntireIntegralCircle.lean)

For example, a nonzero polynomial $C(s)$ always meets the period-shift condition. If $C$ is periodic with the same real period as the profile and has zeros, those zeros can form entire translate orbits. The period-shift theorem gives no conclusion for that choice of relation alone.
