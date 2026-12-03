# Pitch bounded by maximum curvature and radius

Let \(M=\sup|k|\), \(R=\sup\sqrt{P^2+Q^2}=\sup|X|\) for a complete normalized similarity profile, with dilation one and center at the origin. If it has a curvature zero and \(M,R<\infty\), then
\[
\boxed{\displaystyle |b|\le 55\,296 M^7 R^3+48 M^5 R+5 M R.}
\]
This bound holds for every nonstationary periodic support orbit, including every geometrically closed noncircular profile and every rational or irrational tangent holonomy. The existing one-sign rigidity theorem `one_sign_centered_circle_of_period` supplies a curvature zero on its periodic extension. In a fixed disk, every sequence of noncircular closed profiles with \(|b|\to\infty\) must therefore have \(M\ge c_R |b|^{1/7}\) eventually, for a positive disk-dependent constant. A second consequence is that, even without an inflection, every complete solution with \(|k|\) and \(|X|\) under fixed bounds is a circle when \(|b|\) is sufficiently large. [One-sign rigidity](../RadiusBounds/UniformRadiusGapAllPitches.md) · [Compact support theorem and support equations](CompactSupportPitch.md)

Since \(Q'=1+kP\) and \(Q\) is bounded on the whole line, \(M R\ge1\) by averaging over an interval of length tending to infinity. In particular \(M,R>0\). Put \(F=k''+k^3/2=-P-bQ\). Differentiation gives the equation used in both estimates,
\[
k'''+(k^3)'/2=kQ-b(1+kP).
\]

## Where the normal support is small

If at any \(s_0\) one has \(|P(s_0)|\le1/(2M)\), set \(h=1/(12M^2R)\). On \([s_0,s_0+3h]\), \(|P'|=|kQ|\le MR\), and hence \(|P|\le3/(4M)\), \(1+kP\ge1/4\). Evaluate the displayed differential equation at \(s_0+t_1+t_2+t_3\) and integrate over \([0,h]^3\). Three applications of the fundamental theorem of calculus turn the integral of \(k'''\) into a third forward difference, of magnitude at most \(8M\). The integral of \((k^3)'/2\), evaluated first in one variable, has magnitude at most \(M^3h^2\). The \(kQ\) integral has magnitude at most \(MRh^3\). Therefore
\[
 |b|\le 32M h^{-3}+4M^3h^{-1}+4MR
       =55\,296 M^7R^3+48M^5R+4MR.
\]

## Where the normal support is separated from zero

It suffices in the remaining case to assume \(|P(s_0)|>1/(2M)\) at the chosen curvature zero. Suppose \(b\ne0\). Set \(P_0=P(s_0)\), \(\epsilon=|b|^{-1/3}\), \(\sigma=\mathrm{sgn}(b)\), \(t=(s-s_0)/\epsilon\), and \(\kappa(t)=k(s_0+\epsilon t)\). With other coefficients evaluated at the same arclength, the equation becomes
\[
 (D_t^3+\sigma P_0)(\kappa+1/P_0)
  =\sigma(P_0-P)\kappa+\epsilon^3 kQ-\epsilon^2D_t(\kappa^3)/2.
\]
For real \(a\ne0\), let \(G_a\) be the whole-line Green kernel of \(D^3+a\). With \(A=|a|\), partial fractions give
\[
 \|G_a\|_1\le \frac5{3A},\qquad
 \|tG_a\|_1\le \frac3{A^{4/3}},\qquad
 \|G_a'\|_1\le \frac5{3A^{2/3}}.
\]
Indeed the simple poles \(r\) satisfy \(|r|=A^{1/3}\). Each residue is \(1/(3r^2)\). One inverse of \(D-r\) uses the decaying half-line appropriate to the sign of \(\mathrm{Re}\,r\). The three absolute real parts are \(A^{1/3}, A^{1/3}/2, A^{1/3}/2\). Integrating the exponential bounds gives each estimate; the delta terms in the derivative cancel since the three residues sum to zero. Bounded solutions of the homogeneous constant-coefficient equation vanish, so convolution gives the unique bounded solution. The derivative of the bounded \(\kappa^3\) may be transferred to the kernel distributionally. All terms in this formula are defined on the entire real line.

Evaluate at \(t=0\). The Lipschitz estimate \(|P_0-P(s_0+\epsilon t)|\le MR\epsilon |t|\) and the three kernel estimates give
\[
 |P_0|\,|k(s_0)+1/P_0|
 \le 3\epsilon M^2R |P_0|^{-1/3}
       +5\epsilon^3 MR/3 +5\epsilon^2 M^3|P_0|^{1/3}/6 .
\]
At a curvature zero the left side equals one. Since \(1/(2M)<|P_0|\le R\), at least one term on the right is at least \(1/3\), and
\[
 |b|\le\max\{1458 M^7R^3,\;5MR,\;(5/2)^{3/2}M^{9/2}R^{1/2}\}.
\]
The last entry is at most \(4M^5R\) since \(MR\ge1\). Combining this with the first case proves the stated polynomial bound.

## Complete profiles without a curvature zero

For all complete orbits with fixed \(M,R\), the small-normal-support test shows that \(|P|>1/(2M)\) everywhere once \(|b|\) is large. Also \(\|k''\|_\infty\le M^3/2+(1+|b|)R\); comparing a first derivative with a forward difference of \(k\) on a window of length \(|b|^{-1/2}\) gives \(\|v\|_\infty=O(|b|^{1/2})\). The frozen Green estimate, now taken at arbitrary \(s_0\), gives \(kP=-1+O_{M,R}(|b|^{-1/3})\) uniformly, so \(|k|\) is bounded away from zero.

Apply the complete-orbit blow-up argument of the compact support theorem, starting at the equation \(Q'''+(bP+3kv)Q=-g(k,P)\). In the contradiction with \(\|Q\|_\infty/\epsilon^3\to\infty\), the rescaled coefficients still obey \(3\epsilon^3kv=O(\epsilon^{3/2})\) and stay uniformly bounded; \(P'=-kQ\) is uniformly bounded, and every limiting \(P_*\) is nonzero. Thus the same bounded-entire-solution argument proves \(\|Q\|_\infty=O(\epsilon^3)\) and bounds \((Y,Z)=(Q'/\epsilon^2,Q''/\epsilon)\). The identity \(v=(\epsilon Z+k^2Q)/P\) now gives \(\|v\|_\infty=O(\epsilon)\). All four physical support coordinates lie in a fixed compact set, where the full compact-set theorem gives the circle conclusion. No bound on \(v\) was imposed at the start.

The results here are mathematical proofs. The neighboring Lean verification establishes the short-window inequality that uses a bound on \(v\). The third-difference and Green-kernel estimates above give the independent curvature-and-radius bound.
