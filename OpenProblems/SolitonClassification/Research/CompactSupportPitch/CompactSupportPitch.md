# Large rotation forces escape from every fixed compact support set

Normalize the similarity center to the origin and the positive dilation coefficient to one. Write \(T=X_s\), \(N=JT\), \(k\) for signed curvature, \(v=k_s\), \(P=X\cdot N\), \(Q=X\cdot T\), and \(b\) for pitch. The ODE is
\[
 (k,v,P,Q)'=(v,-k^3/2-P-bQ,-kQ,1+kP).
\]

**Compact-set rigidity.** For each compact \(K\subset\mathbb R^4\) there exists \(B(K)<\infty\) such that every complete orbit in \(K\) with \(|b|>B(K)\) is one of the two circle equilibria. Here complete means defined and contained in \(K\) for every real arclength. The theorem permits orbits of infinite geometric period and requires no reflection symmetry or winding hypothesis. The equilibria are \((k,0,-1/k,0)\), where \(k^4=2\), and are common to every pitch. For geometrically closed noncircular profiles, the inflection argument below gives an explicit bound independent of their full period.

**Pitch continuity at any periodic support.** Let \(\Gamma\) be a nonstationary periodic orbit of \(F_{b_*}\). For every \(\eta>0\) there is a tube about \(\Gamma\) such that every complete orbit contained in the tube satisfies \(|b-b_*|<\eta\). This applies also to a forward-trapped orbit after passing to an entire orbit in its omega-limit set. Consequently the twelve rotation-free neighborhoods extend to arbitrary input pitch after shrinking their radius. The hyperbolic rotating neighborhood likewise exhausts every complete orbit in a smaller tube, allowing arbitrary pitch at input. Its permitted local pitch interval can be shrunk with the tube while retaining its core branch. [Twelve pure expanders](../RotationRigidity/RotationRigidity.md) · [Certified rotating expander](../../RotatingCertificate/LocalClassification/LocalClassification.md)

## An explicit local bound at an inflection

Suppose \(|k|\le M\), \(|v|\le V\), \(P^2+Q^2\le R^2\). Define \(D=R(V+M^2)>0\), \(G=M^3/2+R\), \(d=1/(2D)\). Suppose \(k(s_0)=0\) and the above bounds hold on \([s_0-d,s_0+d]\). Then
\[
                       |b|\le 32 V D^2+8 G D .
\]
Indeed \(Q'(s_0)=1\) and \(|Q''|=|vP-k^2Q|\le D\), so \(Q'\ge1/2\) on the interval. The right-half integral of \(Q\) minus its left-half integral equals \(\int_0^d(Q(s_0+t)-Q(s_0-t))\,dt\ge d^2/2\). Integrating \(v'\) on both halves and subtracting shows that \(|b|d^2/2\le4V+2dG\). The displayed bound follows. Every geometrically closed noncircular similarity profile has a curvature zero by the established one-sign rigidity, so the estimate applies on its periodic extension. It also applies directly at an inflection of a nonclosed profile. [One-sign classification and its use on closed curves](../RadiusBounds/UniformRadiusGapAllPitches.md)

## Uniform estimates in a fixed compact set

Argue by contradiction with a sequence of complete nonstationary orbits inside \(K\) and \(|b_n|\to\infty\). All small-o statements below are uniform along the whole corresponding orbit. Pass to a subsequence with \(\sigma=\operatorname{sgn}(b_n)\) constant, and put \(\epsilon=|b_n|^{-1/3}\). The orbit closure is compact and invariant: for a convergent sequence of states on the orbit, take time translates around these states and pass to the limit on each bounded interval. The polynomial ODE at fixed \(b_n\) is smooth and all translated segments remain in \(K\).

Integration of \(v'\) over any interval of length \(h>0\) bounds the absolute integral of \(Q\) by \((2V+hG)/|b_n|\). Since \(|Q'|\le 1+MR\), comparison with the initial value on that interval gives
\[
 |Q(s)|\le (2V/h+G)/|b_n| + (1+MR)h/2 .
\]
Take \(h=|b_n|^{-1/2}\). Thus \(Q\to0\), and \(Q'\to0\) also follows by the same difference-quotient estimate using the uniform bound on \(Q''\). In particular \(kP=-1+o(1)\). Both \(|k|\) and \(|P|\) are bounded away from zero. The sign of \(P\) is constant on each orbit and can be fixed along a subsequence.

Differentiating the equations gives the exact identity
\[
 Q'''+(bP+3kv)Q=-(P^2+k^2+3k^3P/2)=:-g(k,P).
\]
We claim \(\|Q\|_\infty=O(\epsilon^3)\). Otherwise set \(m_n=\|Q\|_\infty\) with \(m_n/\epsilon^3\to\infty\), and choose \(s_n\) where \(|Q|\ge m_n/2\). The functions \(x_n(t)=Q(s_n+\epsilon t)/m_n\) are bounded by one and satisfy
\[
 x_n'''+(\sigma P+3\epsilon^3kv)x_n=-\epsilon^3g(k,P)/m_n .
\]
Here the coefficients are evaluated at \(s_n+\epsilon t\). The third derivatives are uniformly bounded. The first and second derivatives are then uniformly bounded by evaluating Taylor's formula at \(t\pm1\), subtracting and adding, respectively. On compact \(t\)-intervals a subsequence converges in \(C^2\); the equation gives the limiting third derivative. As \(P'=-kQ\) is uniformly bounded, the rescaled \(P\) converges locally uniformly to a constant \(P_*\ne0\). The limit solves \(x'''+\sigma P_* x=0\) on the entire real line. This constant-coefficient equation has no nonzero bounded entire solution: its three distinct characteristic roots have nonzero real parts. This contradicts \(|x(0)|\ge1/2\).

## Identification of the fast and slow variables

In fast time \(t=s/\epsilon\) set
\[
 X_1=Q/\epsilon^3,\qquad Y=Q'/\epsilon^2,\qquad Z=Q''/\epsilon.
\]
In this section \(X_1\) is a scalar rescaled support coordinate, distinct from the plane position \(X\). The bound just proved controls \(X_1\). Its third fast derivative is bounded by the exact equation, so the same Taylor argument bounds \(Y,Z\). With dots denoting fast derivatives, the full system becomes
\[
\begin{split}
\dot P&=-\epsilon^4 k X_1,\qquad \dot X_1=Y,\qquad \dot Y=Z,\\
\dot Z&=-\sigma P X_1-3\epsilon^3kvX_1-g(k,P),\\
k&=(\epsilon^2Y-1)/P,\qquad v=(\epsilon Z+k^2\epsilon^3X_1)/P .
\end{split}
\]
All expressions are smooth for \(P\ne0\), including at \(\epsilon=0\). Shift to any rescaled time and take a subsequential complete limit on bounded intervals. Now \(P=P_*\) is constant, \(k=-1/P_*\), and the bounded entire solution of the inhomogeneous linear third-order equation is unique. Consequently the rescaled states approach the following graph uniformly on the whole orbit:
\[
 Y=Z=0,\qquad X_1=-g_0(P)/(\sigma P),\qquad g_0(P)=P^2-1/(2P^2).
\]
Indeed a sequence of points a fixed distance away from this graph would give a shifted limit violating that conclusion.

At a maximum or minimum of \(P\) on the compact orbit closure, its derivative along the complete trajectory through that extremum vanishes. Since \(k\ne0\), one has \(Q=X_1=0\) there. Both extrema of \(P\) therefore approach the unique root \(P_0\) of \(g_0\) of the chosen sign. Hence \(P\to P_0\) and \((X_1,Y,Z)\to(0,0,0)\) uniformly. The point \((P_0,0,0,0)\) in these rescaled variables is an exact equilibrium for every \(\epsilon\), since \(P_0^4=1/2\).

## Exclusion of small nonconstant complete orbits

Let \(\delta_n\) be the maximum norm distance of the rescaled orbit closure to \((P_0,0,0,0)\). The sequence is nonstationary, hence \(\delta_n>0\), and the previous step shows \(\delta_n\to0\). Subtract the exact equilibrium and divide all four variables by \(\delta_n\). Every sequence of shifts has a subsequence converging on bounded fast-time intervals to a complete solution of the limiting linearization. This follows from the smooth rescaled vector field, its exact vanishing at the equilibrium for every \(\epsilon\), and the uniform convergence of its first derivative there. Writing \((p,x,y,z)\) for the normalized differences gives
\[
 \dot p=0,\qquad \dot x=y,\qquad \dot y=z,\qquad \dot z=-\sigma P_0x-4P_0p .
\]
Here \(g_0'(P_0)=2P_0+P_0^{-3}=4P_0\). As before every bounded entire solution has \(p\) constant, \(y=z=0\), and \(x=-4p/\sigma\).

Take first a sequence of points realizing maximum norm distance \(\delta_n\). Some limiting coordinate has absolute value one, so the limiting \(p\) is nonzero. Along this subsequence \(\max |P-P_0|/\delta_n\) stays bounded below. Now shift instead to points attaining that last maximum. They have \(X_1=0\) since they are extrema of \(P\), yet their normalized limits have \(p\ne0\). This contradicts \(x=-4p/\sigma\) and finishes the compact-set theorem. It uses neither a center-manifold theorem nor a nonzero limit for the geometric or support period.

## Pitch continuity and its local consequences

For complete solutions trapped in a sequence of tubes shrinking to a nonstationary periodic orbit \(\Gamma\), choose a fixed compact outer tube disjoint from the two circle equilibria. Compact-set rigidity bounds their pitches. Pass to a sequence of initial states and pitches converging to a point of \(\Gamma\) and a value \(b_0\). Continuous dependence on each bounded time interval gives a complete \(F_{b_0}\)-orbit in \(\Gamma\). Its \(Q\) cannot vanish identically, since \(Q'=1+kP\), \(P'=-kQ\) and the support equations would then give a circle equilibrium. At a point with \(Q\ne0\), the pair \((-kQ,1+kP)\) cannot vanish. The limiting vector field is tangent to the reference orbit. Comparison of this pair fixes its proportionality to the reference field at one, and comparison of the second components forces \(b_0=b_*\). Every subsequential limit has this value. For forward confinement, choose the tube with closure inside the complete-orbit tube and use any entire orbit in the compact omega-limit set.

At the twelve pure center-crossing references the existing local rigidity with small input pitch now forces every closed profile in a sufficiently thin tube to have pitch zero. Its forward escape theorem gives the same pitch conclusion for all forward-trapped trajectories. At the certified positive-pitch hyperbolic orbit every complete confined orbit belongs to its existing branch; the rational holonomy test still determines exactly which of them reconstruct closed plane curves. These applications concern support tubes about the specified orbits. The magnitude of \(B(K)\) for arbitrary complete orbits is qualitative; the explicit inflection-window bound is available for geometrically closed noncircular profiles. [Forward trapping at the twelve pure examples](../RotationRigidity/ForwardEscape.md)

The compactness, limiting entire equations and final contradiction are mathematical proofs. An independent exact rational-polynomial check verifies the support derivatives, four rescaled equations, limiting scalar and linearization used above. In an environment with Python and python-flint, run `python check_compact_pitch.py`. [Exact checker](check_compact_pitch.py)
