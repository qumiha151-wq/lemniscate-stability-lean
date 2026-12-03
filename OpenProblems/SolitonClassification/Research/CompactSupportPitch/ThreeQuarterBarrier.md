# A three-quarter curvature barrier for complete similarity profiles

Normalize the dilation coefficient to one and put the similarity center at the origin. Let \(c_*=2^{1/4}\). Every noncircular similarity profile defined at all real arclengths with bounded position and bounded curvature satisfies
\[
             \inf_s k(s)<-3c_*/4,\qquad \sup_s k(s)>3c_*/4 .
\]
The pitch can be any real number. The immersion can be open, its arclength domain can have infinite geometric period, and its curvature derivative requires no prior bound. In particular all such profiles have an inflection, so the [explicit curvature-and-radius pitch bound](CurvatureRadiusPitch.md) applies to **all** of them. For fixed upper bounds on radius and absolute curvature, both strict inequalities above have a uniform positive margin over the whole noncircular class. These results also apply to a periodic support with irrational geometric holonomy.

For a forward-complete solution with bounded position and curvature there is an alternative. Its support converges to one of the two circle equilibria, or
\[
 \liminf_{s\to+\infty}k(s)<-3c_*/4,
 \qquad \limsup_{s\to+\infty}k(s)>3c_*/4.
\]
The same conclusion holds at the backward end of a bounded semiorbit. In particular confinement to one curvature half-space even asymptotically forces convergence at that end. Arclength here is the independent variable of the similarity profile.

## A polynomial identity

Take \(c=c_*\) or \(c=-c_*\), \(F=-P-bQ=k''+k^3/2\), \(x=k/c\), \(y=cF\). The support variables and stresses are
\[
 P=X\cdot N,\quad Q=X\cdot T,\quad v=k',\qquad
 S_D=vP+k^2Q/2,\quad S_R=vQ-k^2P/2-k.
\]
Define the scalar
\[
 \Psi_c=-c^2(S_D+bS_R)+Q-bP-cv .
\]
The equations \(P'=-kQ\) and \(Q'=1+kP\) give
\[
 (S_D+bS_R)'=-F^2+k^2/2,\quad (Q-bP)'=1-kF,\quad v'=F-k^3/2.
\]
Since \(c^4=2\), it follows that
\[
\boxed{\displaystyle
 \Psi_c'=y^2-x^2-(xy-1)-(y-x^3)
         =\bigl(y-(x+1)/2\bigr)^2+(x-1)^2(x+3/4).}
\]
The coefficient \(3/4\) comes from completing the square in \(y\). It exceeds the coefficient obtained by using two separate squares for the force moments. The earlier half-RMS pinching and the moment balances apply to periodic orbits. This identity gives a fixed-curvature threshold and also controls nonperiodic trajectories. [Periodic support identities](../../SolitonClassification/OneSignCurvature.lean)

## Complete trapping

Boundedness of \(k,P,Q\) bounds \(k''=-k^3/2-P-bQ\) along the solution for its fixed \(b\). Taylor's formula on intervals of length one then bounds \(v\) uniformly. Thus the support states have compact closure, and \(\Psi_c\) is bounded. The closure of a complete trajectory is invariant: time translates through any converging sequence of its points have a subsequence converging on each compact interval, by smoothness of the polynomial support field and the compact state bounds.

Suppose \(k/c\ge-3/4\) everywhere on a complete orbit. Then \(\Psi_c\) is nondecreasing and has a limit at each end. The alpha- and omega-limit sets are nonempty, compact and invariant; on each set \(\Psi_c\) equals its corresponding limiting constant. Every complete orbit in either set has \(\Psi_c'=0\) identically. From the two nonnegative terms in the boxed identity, \(y=(x+1)/2\) and \(x\in\{1,-3/4\}\) everywhere on such an orbit. Continuity makes \(x\) constant. Then \(v'=0\) implies \(y=x^3\); this excludes \(x=-3/4\). The remaining case has \(k=c\), \(F=1/c\) and \(P+bQ=-1/c\). Differentiating gives \(0=-cQ+b(1+cP)=-c(1+b^2)Q\), hence \(Q=0\), \(P=-1/c\). The zero-dissipation invariant set consists only of the single equilibrium \(e_c=(c,0,-1/c,0)\).

Both end limits of \(\Psi_c\) are therefore equal to \(\Psi_c(e_c)\). Monotonicity makes \(\Psi_c\) constant on the entire original orbit, so the orbit itself is \(e_c\). Applying this argument for each sign of \(c\) gives the two asserted strict excursions for every complete noncircle. At each excursion there is a finite arclength realizing the corresponding strict comparison.

## One-sided limits and a uniform margin

For a bounded semiorbit consider its compact omega-limit set. If \(\liminf k/c\ge-3/4\), this set is contained in the indicated closed half-space. Every point in it lies on a complete confined orbit, and by the preceding proof that orbit is \(e_c\). A precompact semiorbit with this singleton omega-limit converges to \(e_c\). The same argument with the opposite sign of \(c\) proves the alternative, including asymptotic half-space conditions reached through arbitrarily small excursions outside the half-space. Time reversal of the limit-set argument treats the negative arclength end.

Finally fix positive upper bounds \(M\) on \(|k|\) and \(R\) on \(|X|\). Every complete noncircle in the class has an inflection by the first result. The explicit inflection estimate gives a uniform bound on \(|b|\) from \(M,R\). Thus \(k''\), \(v\), and the four-state derivatives are uniformly bounded. If the lower excursion margins tended to zero, shift each trajectory to a point whose curvature differs from its infimum by a positive quantity tending to zero. A subsequential complete limit lies entirely in \(k\ge-3c_*/4\) and takes the value \(-3c_*/4\) at its marked point. The half-space theorem identifies the limit with \(e_{c_*}\), a contradiction. Applying the same reasoning at the upper excursions gives the other uniform margin. Its numerical size depends on the class and is not estimated here.

## Lean verification

The theorem `ClosedSimilarity.ThreeQuarter.two_curvature_excursions` takes the actual four support differential equations on the whole arclength line, bounds on curvature and the two position components, and the exclusion of a circle equilibrium. It proves both strict excursions. The theorem `complete_geometric_halfspace` proves the corresponding oriented circular state at every arclength from a half-space assumption. Neither entry requires periodicity, a limit orbit, compact-set invariance, an interval ODE oracle or any Taylor mesh. The proof bounds the curvature derivative, constructs a bounded Lipschitz extension and proves that the entire support trajectory through each closure point stays in that closure. It then applies the compact-set result and the pointwise derivative of the explicit potential. The forward-limit alternative and the uniform additional margin above are mathematical arguments. [Lean entry points](../../SolitonClassification/ThreeQuarterCurvature.lean) · [Closure realization](../../SolitonClassification/ThreeQuarterComplete.lean) · [Physical trapping theorem](../../SolitonClassification/ThreeQuarterTrapping.lean) · [Verification record](ThreeQuarterVerification.json)
