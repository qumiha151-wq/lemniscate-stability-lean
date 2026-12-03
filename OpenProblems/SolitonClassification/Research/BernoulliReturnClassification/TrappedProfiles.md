# Complete and forward-trapped similarity profiles near six support orbits

At each of the six normalized reflected expanders in [the Bernoulli proof](BernoulliLocalClassification.md) and [the five additional certificates](../FiveReflectedReturnClassifications/FiveLocalClassifications.md) one can choose a tubular neighborhood of its primitive support orbit with the following two properties.

1. Every support solution that stays in the tube for all real arclength has zero pitch and is a reflected branch member. Every sufficiently close member of that branch stays in the tube. This includes irrational angles, whose oriented plane profiles have no finite period.
2. Every solution that stays in the tube for all positive arclength has zero pitch. After a constant arclength shift and plane rotation its position, tangent and support state converge exponentially to those of one reflected branch member. The orientation-reversed time statement holds for solutions that stay in the tube for all negative arclength.

These conclusions require neither self-intersection nor any prescribed turning number, period, or axis of the tested solution. Normalization centers the similarity generator and scales its positive dilation coefficient to one. The two-direction result describes the maximal invariant set inside the tube. The one-direction statement permits solutions on its stable side that do not themselves belong to the branch.

## Bounding arbitrary pitch for complete trapped trajectories

Write \(F_b=(v,-k^3/2-P-bQ,-kQ,1+kP)\). On a fixed compact tube about any of the six reference support orbits there are constants \(m>0\) and \(C\) such that
\[
Q^2+(Q')^2\ge m,\qquad |Q''|=|vP-k^2Q|\le C.
\]
The former bound is verified in the six certificates. In a positive time interval \([0,H]\) let \(D_H=H^{-1}\int_0^H Q^2\). Both integrations by parts used for periodic profiles remain valid with boundary terms:
\[
\begin{split}
m &\le D_H+C\sqrt{D_H}+[QQ']_0^H/H,\\
bD_H &=H^{-1}\int_0^H \{v(1+kP)-(k^3/2+P)Q\}\,ds-[vQ]_0^H/H.
\end{split}
\]
The endpoint numerators and the integrand in the second line are uniformly bounded on the compact tube, independently of \(b\). Take a subsequence \(H\to\infty\) along which \(D_H\) converges. Its limit satisfies \(m\le D+C\sqrt D\), which gives a uniform positive lower bound on \(D\) and a uniform upper bound on \(|b|\). In particular on each complete trapped trajectory some state has \(|Q|\) uniformly bounded away from zero.

Consider now any sequence of complete trajectories trapped in tubes shrinking to a reference orbit. The indicated states and their pitches have a convergent subsequence. Continuous dependence of the polynomial ODE gives, for short times in both directions, a limiting trajectory contained in the reference orbit. At the selected state \(Q\ne0\) the pair \((-kQ,1+kP)\) cannot vanish. Comparing these components of the limiting vector field with the pure reference field shows that their tangent proportionality factor equals one. Their second components then force the limiting pitch to vanish. Thus all complete trajectories in one sufficiently thin tube have pitch as small as the local section argument requires.

## All-time trajectories

In the section coordinates \((a,y_s,y_u)\) of the Bernoulli proof, let \(Y_j=\max(|y_{s,j}|,|y_{u,j}|)\) for successive returns. A complete trapped trajectory gives a doubly infinite sequence indexed by \(j\in\mathbb Z\). The return is the one near the primitive support period. The phase coordinate along the tube has strictly positive speed, bounded away from zero. Thus return times extend indefinitely in both directions.

Let \(M=\sup_{j\in\mathbb Z}Y_j\). The linear stable multiplier and the reciprocal of the unstable multiplier have absolute value at most \(\rho<1\). The stable recurrence read forward and the unstable recurrence solved backwards give
\[
M\le \rho M+C(|b|+M^2).
\]
Taking a supremum only requires a uniform bound and does not require its attainment. Shrinking the tube absorbs \(CM^2\), so \(M\le C'|b|\). If \(b\ne0\), the center increments \(a_{j+1}-a_j=b\beta(a_j)+O(b^2)\) all have one sign and absolute value at least \(\eta |b|/2\), where \(\inf |\beta|\ge\eta>0\). Their partial sums are unbounded although \(a_j\) stays in a bounded interval. Therefore \(b=0\), \(M=0\), and the section point is a fixed point on the reflected branch. Conversely the nearby reflected branch consists of fixed section points; the corresponding complete support orbits vary continuously with the angle and stay in the chosen open tube near its central member. Geometric closure still requires the rational-angle condition from the shooting and holonomy proof.

## Trapping in forward arclength and exponential asymptotics

Use an inner tube with compact closure in the all-time tube. For any trajectory trapped there for positive arclength, its omega-limit set is nonempty, compact and invariant for its fixed pitch. To see two-sided invariance, take a sequence of time shifts going to infinity at an accumulation point. All finite segments of these shifted solutions stay in the same compact set, on which the field for this fixed pitch is bounded and locally Lipschitz. A diagonal limit gives a complete trajectory through the point. The first result applied to this trajectory forces the pitch of the original solution to be zero. The small-pitch transverse section and its uniformly bounded positive return times now apply to the original solution as well.

Put \(M_j=\sup_{i\ge j}Y_i\), and take the tube so small that \(M_0\le\epsilon\). For the unstable coordinate \(u_i\), solving the recurrence backwards over arbitrarily many future steps gives \(|u_i|\le C M_i^2/(1-\rho)\). For the stable coordinate \(s_i\), iterating forwards \(N\) steps gives, for \(i\ge j+N\),
\[
 |s_i|\le \rho^N M_j+C M_j^2/(1-\rho).
\]
These estimates imply \(M_{j+N}\le(\rho^N+C\epsilon/(1-\rho))M_j\). Choose \(N\) and then \(\epsilon\) to make this coefficient less than one. It follows that \(Y_j=O(\sigma^j)\) for some \(0<\sigma<1\). At pitch zero the center increments are \(O(Y_j^2)\). The center coordinate therefore converges exponentially to one value \(a_\infty\) on the fixed curve. A slightly larger coordinate interval contains the closure of the one used for the inner tube.

The return time and the real lift of the tangent-angle increment are smooth functions of the section point. Their differences from the limiting period \(T(a_\infty)\) and angle \(2a_\infty\) are consequently \(O(\sigma^j)\). Summing gives fixed limiting arclength and angle offsets, with errors \(O(\sigma^j)\) at successive returns. Smooth dependence on the uniformly bounded intervening lengths extends the estimate to every arclength. The reconstruction \(T=(\cos\phi,\sin\phi)\), \(X=QT+PN\) gives exponential convergence of the actual normalized position and tangent after these offsets. The argument for negative arclength uses the inverse section map, interchanging the two hyperbolic directions.

This extension uses the six existing interval return certificates. Its compactness and dynamical arguments are mathematical proofs. They impose no global boundedness condition on solutions outside the specified neighborhoods.
