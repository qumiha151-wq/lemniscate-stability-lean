# A sharp-order upper bound for the normal graph index at increasing length–energy records

Let \(X\) be a smooth closed immersed plane curve of length \(L>0\). In arclength coordinates put \(E=\frac12\int k^2\), \(F=k_{ss}+k^3/2\), \(D=\int F^2\), and \(U=EL\). Let \(I\) be the negative index of the Hessian of \(E\) in affine normal graph coordinates. There is an estimate for every slice,
\[
 I\le 2+2(8192L\!\int k^2)^{1/2}+2(8192 L^5D)^{1/6}. \tag{1}
\]
On an actual smooth free elastic flow, at every time with \(U'\ge0\) this gives
\[
 I\le 2+267\sqrt U . \tag{2}
\]
The exponent \(1/2\) is optimal even among primitive pure expanders of a single prescribed nonzero turning number. Without the derivative sign, there are smooth strictly convex embedded unit-turning curves with any fixed \(U>2\pi^2\) and arbitrarily large index. The two upper bounds are fully verified in Lean for actual closed Frenet curves and for genuine normal free elastic flows. Whether \(U\) stays bounded along each individual global flow is still open. The sharpness and fixed-energy constructions below have written proofs. We use the [normal graph Hessian and its formalized coercivity](../../LengthGrowth/ActualFlow/GraphHessianCoercivity.lean) and the [index lower bound on increasing records](../RectangularMorseIndex/MorseIndexAndLength.md).

## A local curvature estimate

Lean verifies the [one-dimensional amplitude and record dissipation estimates](../../LengthGrowth/ActualFlow/LocalIndexEstimates.lean), the sign of the circle Fourier symbol, and the [finite partition estimate](../../LengthGrowth/ActualFlow/IndexPartition.lean) for a negative subspace with two endpoint evaluations per cell. The partition theorem includes the discrete Hölder inequalities and the injection of the negative subspace into the endpoint data. The [closed-curve partition](../../LengthGrowth/ActualFlow/PhysicalIndexPartition.lean) is constructed from the true curvature and force integrals. The [pointwise cell estimate](../../LengthGrowth/ActualFlow/PhysicalIndexCell.lean) and [full-period rank estimate](../../LengthGrowth/ActualFlow/PhysicalIndexUpperBound.lean) establish (1) for actual curves. The [increasing-product theorem](../../LengthGrowth/ActualFlow/IncreasingRecordIndex.lean) defines the index using the dimensions of smooth negative families and proves (2) from the physical time derivative. Its hypotheses are a normal free elastic flow, positive time, and a nonnegative derivative of the length–energy product.

On an interval \(J\) of length \(h\) put \(a=h\int_J k^2,\ b=h^5\int_J F^2\). The rescaled curvature \(z(x)=hk(s_0+hx)\) on \([0,1]\) satisfies \(z''+z^3/2=f,\ \int z^2=a,\ \int f^2=b\). Choose \(x\in[0,1/4]\), \(y\in[3/4,1]\) with \(|z(x)|,|z(y)|\le2\sqrt a\); averaging on those intervals gives both points. The mean value theorem then gives a point with \(|z'|\le8\sqrt a\). Integrating \(z''\) from this point and then integrating \(z'\) from \(x\) gives
\[
 \|z\|_\infty \le 10\sqrt a +\int_0^1 |z''|
 \le 10\sqrt a+\sqrt b+\tfrac12 a\|z\|_\infty .
\]
Consequently \(a+b\le1/4096\) implies \(\|z\|_\infty\le20\sqrt a+2\sqrt b\le22/64<1/2\).

The integrated normal graph Hessian density on the periodic curve is
\[
 (v'')^2+3k^2vv''+k^4v^2+\tfrac12 k^2(v')^2.
\]
It bounds \(\frac12(v'')^2-\frac72 k^4v^2\) pointwise after the global integration by parts. Impose \(v=v'=0\) at the left end of \(J\). Two integrations and Cauchy–Schwarz give \(\|v\|_{\infty,J}^2\le h^3\int_J(v'')^2/3\). If \(a+b\le1/4096\), then \(h\|k\|_{\infty,J}\le1/2\), so the lower bound integrated on \(J\) is nonnegative.

## Partition and record sign

Partition one period starting from a fixed seam. Continue each interval until \(h\int_J k^2+h^5\int_J F^2=1/4096\), or end at the final seam if that value is not reached. Continuity and monotonicity in the right endpoint give these intervals. Boundedness of the two smooth integrands on the compact curve gives a positive minimum length for any interval reaching equality; hence the procedure terminates. Each full interval belongs to at least one of two groups: \(a\ge1/8192\) or \(b\ge1/8192\). Assign a tie to either group. By Hölder on the disjoint intervals,
\[
 \sum_J (h\!\int_J k^2)^{1/2}\le (L\!\int k^2)^{1/2},\qquad
 \sum_J(h^5\!\int_J F^2)^{1/6}\le (L^5D)^{1/6}.
\]
Thus their number plus a possible last interval is bounded by half the right side of (1). Clamping at each left endpoint costs at most two independent linear constraints per interval. The Hessian is nonnegative on their common kernel. This proves (1) by restricting the evaluation map to any negative definite subspace.

On a smooth free flow, \(E'=-D\) and \(L'=\int kF\). If \(U'\ge0\), then \(LD\le E L'\le E\sqrt{2ED}\). This gives \(L^5D\le2U^3\), also when \(D=0\). In (1) use \(L\int k^2=2U\) and \(2(16384)^{1/6}<11\), which yields (2).

## Sharpness

For the \(m\)-covered unit circle, \(U=2\pi^2m^2\) and \(U'=0\). Its Hessian on a Fourier mode of arclength frequency \(\xi=j/m\) has symbol \(\xi^4-\tfrac52\xi^2+1=(\xi^2-1/2)(\xi^2-2)\). Each positive integer \(m/\sqrt2<j<\sqrt2m\) gives two real negative directions, and these exhaust the negative spectrum. Thus \(I/\sqrt U\to1/\pi\).

There are also primitive examples at fixed turning number. On the [two-sided branch through the Bernoulli lemniscate](../../../SolitonClassification/Research/ZeroAngleBranch/ZeroAngleBranch.md), fix a nonzero \(p\) and let the coprime denominator \(q\) tend to infinity. Each actual profile comprises \(2q\) congruent or reflected half-arcs. The half-arclength tends to a positive number; the integrated squared curvature on one such arc converges to a positive number by smooth dependence on its initial data. The physical maximum curvature stays bounded. Consequently \(U\asymp q^2\), and the maximum curvature in the units where the average squared curvature is one also stays bounded. Each homothety has \(U'=0\). The existing [lower bound \(I\ge c\sqrt{2U}/M\)](../RectangularMorseIndex/MorseIndexAndLength.md) in these units yields \(I\ge c_p\sqrt U\) for all sufficiently large \(q\). This sharpness assertion uses the branch's outward-rounded certificate.

## Large index at fixed length and fixed energy away from records

Fix any \(\epsilon>0\), set \(L=2\pi\), and choose a nonzero smooth nonnegative function \(\eta\) supported in \((-1,1)\). On the arclength circle place \(n\) copies of \(\eta((s-s_j)/w)\) at equally spaced centers, with \(w=n^{-10}\). Let \(B\) be their sum minus its spatial mean. For large \(n\) their supports are disjoint. Put
\[
 A=\sqrt{\epsilon/\int B^2},\qquad k=1+AB.
\]
Since \(\int B^2=nw\int\eta^2-(nw\int\eta)^2/(2\pi)\), one has \(A\asymp_\epsilon n^{9/2}\). Between the bumps \(k=c=1-O_\epsilon(n^{-9/2})>0\). This curvature has integral \(2\pi\) and \(\int k^2=2\pi+\epsilon\) exactly. Each cell turns by \(2\pi/n\). On reconstructing the unit tangent, successive cell displacements are consecutive rotations of the first, so their sum is zero for \(n\ge2\). The resulting regular closed curve has positive curvature and turning number one, hence is strictly convex and embedded. Its product is exactly \(2\pi^2+\pi\epsilon\).

Here is one negative test per cell. Use local arclength \(x=s-s_j\). Choose a fixed smooth cutoff \(\chi\) supported in \((-\pi,\pi)\), equal to one on \([-1,1]\). Define
\[
 H(x)=\int_{-\infty}^x(x-y)\eta(y/w)^2\,dy,\qquad
 v(x)=\chi(nx)(1-A^2 H(x)).
\]
On \(|x|\le w\), \(v=1+O(A^2w^2),\ v'=O(A^2w),\ v''=-A^2\eta(x/w)^2\). Dividing the integrated Hessian on this region by \(A^4w\) and changing variable to \(x/w\), the contributions of its four terms converge respectively to \(\int\eta^4,\ -3\int\eta^4,\ \int\eta^4,\ 0\). These limits follow uniformly on the fixed integration interval since \(A^{-1}\to0,\ A^2w=O(n^{-1})\) and \(A^2w^2\to0\). Thus the leading contribution is strictly negative. On the rest of the cell \(k=c=O(1)\). The affine continuation of \(H\) there has slope \(O(w)\) and magnitude \(O(w/n)\), giving \(v=O(1),\ v'=O(n),\ v''=O(n^2)\). Its Hessian contribution is \(O(n^3)=o(A^4w)\), as \(A^4w\asymp_\epsilon n^8\). Hence each test has negative Hessian. Their disjoint supports give an \(n\)-dimensional negative subspace.

For these examples \(L'=\frac12\int k^4-\int k_s^2<0\) initially for large \(n\): the two integrals have orders \(n^9\) and \(n^{20}\), respectively. Since \(E'=-D\), also \(U'<0\). Choosing successively smaller positive \(\epsilon\) and sufficiently large \(n\) shows that \(I\) can diverge along a sequence with \(U\downarrow2\pi^2\).
