# Motion of the Bernoulli crossing

Write \(L(\theta)\) for the verified physical half-length and set \(s_0=L(0)/2\). In support coordinates \(P,Q\), the derivative of squared distance to the expansion center with respect to arclength is \(2Q\). The Bernoulli crossing satisfies \(P=Q=0\). The Lean theorem `central_radial_response` gives a differentiable function \(s(\theta)\) with \(s(0)=s_0\). In a neighborhood of \((0,s_0)\), the zero set of \(Q\) is exactly the graph of this function. Along that graph the signed normal support satisfies

\[
 P(\theta,s(\theta))=c\theta+o(|\theta|),
 \qquad \frac13<c<\frac12.
\]

The distance to the center at this critical point therefore has leading term \(c|\theta|\). The written analysis of the full profile, its winding around the center and its intersections is in [CenterWinding.md](CenterWinding.md).

The kernel check obtains the derivative from the physical variational equations. It joins 277 steps of the broad shooting enclosure and integrates the actual remaining time to \(L/2\). This gives \(0.994\pm0.003\) for the initial-radius sensitivity of \(P\) and \(-0.472\pm0.003\) for its initial-curvature sensitivity. The physical shooting equations give \(Jv=(0,0,1)\) for the derivative \(v\) of the selected root. Reflection makes its duration coordinate zero. Using the first and third rows of the verified terminal matrix gives the displayed bounds. At the crossing \(P_s=0\) and \(Q_s=1\), so the movement of the critical point leaves the derivative of \(P\) unchanged.

For each fixed integer tangent winding \(p\), `period_difference_tends_to_zero` gives

\[
  2qL(p\pi/q)-2qL(0)\longrightarrow 0.
\]

At all sufficiently large denominators coprime to \(|p|\), the previously verified primitive-period theorem identifies the first term as the geometric period. The limit follows from \(L'(0)=0\).
