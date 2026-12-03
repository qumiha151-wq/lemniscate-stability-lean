# A length-growth bound from the force after projecting away similarities

For a closed physical free elastic flow let \(E=\tfrac12\int k^2ds\), \(F=k_{ss}+k^3/2\), \(D=\int F^2ds\), and \(U=EL\). At any time one can choose an independent translation \(p\in\mathbb C\) and rotation coefficient \(b\in\mathbb R\). Use the normal component of the unit-dilation generator including these rigid motions,
\[
       q=N\cdot[p+(1+ib)X],\qquad I=\int q^2\,ds .
\]
Define \(d=D-E^2/I\), \(B=2E-L^2/I\). Then \(I>0\), \(d,B\ge0\), and
\[
                 U'\ \le\ E\sqrt{Bd}-L d.                              \tag{1}
\]
All the quantities on the right are obtained from one curve and its derivatives. In particular, no evolution equation for the selected \(p,b\) is required.

The Lean theorem applies (1) to a smooth forward immersion satisfying the normal free elastic equation. If a continuously differentiable function \(A\) on positive times is continuous and bounded above on the whole forward ray and, at each positive time, some choice of \(p,b\) satisfies \(E\sqrt{Bd}-Ld\le U A'\), then this flow satisfies \(L(t)\le C(1+t)^{1/4}\). In particular a continuous time upper bound on the positive part of \((E\sqrt{Bd}-Ld)/U\) with finite integral suffices, by taking its primitive. The general question asks whether the length bound holds without any such assumption. [Lean proof](../../../LengthGrowth/ActualFlow/SimilarityWork.lean) · [Cumulative verification](SimilarityVerification.json)

## Virials of the similarity group

For \(V=p+(a+ib)X\), the scalar support \(N\cdot V\) satisfies
\[
 \int F(N\cdot V)\,ds=-aE,\qquad \int k(N\cdot V)\,ds=-aL.
\]
For the force identity put \(W=k^2T/2+k_s N\), so \(W_s=FN\). The derivative of \(W\cdot V-bk\) is \(F(N\cdot V)+ak^2/2\). For the second identity differentiate \(T\cdot V\). Both fluxes agree at the endpoints of the period, and neither calculation uses embeddedness. Taking \(a=1\), positivity of \(L\) and Cauchy–Schwarz give \(I>0\).

The fields \(F+Eq/I\) and \(k+Lq/I\) are the orthogonal residuals after projecting away the line spanned by \(q\) in \(L^2(ds)\). Their squared norms are \(d\) and \(B\), and their inner product is \(\int kF\,ds-LE/I\). Thus Cauchy–Schwarz gives
\[
       \bigl(\textstyle\int kF\,ds-LE/I\bigr)^2\le Bd .
\]
Substitution of the actual evolution law \(U'=E\int kF\,ds-LD\) gives (1). Integration of \((\log U-A)'\le0\) bounds \(U\). The existing single-flow equivalence then gives the fourth-root length bound. These two virials, strict positivity of \(I\), the covariance estimate, (1), and the growth implication are verified in Lean.

## Optimizing the support

For the additional geometric interpretation, let \(\mathcal R\) be the finite-dimensional span of the normal components of all infinitesimal translations and rotations. Orthogonally project \(X\cdot N\) onto \(\mathcal R^\perp\) and call the result \(H\). Its squared norm is \(\min_{p,b}I\), attained by some choice in the formula above because the subspace is finite dimensional. The two virials at \(a=0\) give \(F,k\perp\mathcal R\). Therefore \(d\) for this minimizing choice equals the squared distance \(D_{\rm shape}\) from the physical force to the complete space of similarity normal velocities, and \(B\) is the corresponding squared residual of curvature. This identification uses ordinary finite-dimensional projection and is given here as an analytic argument. A circle can have dependent rotation and translation modes, so no inverse of a potentially singular Gram matrix is needed.

When \(B=0\), (1) gives \(U'\le0\). When \(B>0\), write \(r=L\sqrt d/(E\sqrt B)\). The positive part of the upper bound for \((\log U)'\) is
\[
                 \frac{EB}{L^2}r(1-r)_+ .
\]
The condition \(r\ge1\) is equivalent to \(L^2D\ge2E^3\) for every choice of support. The projection sharpens the estimated growth in the range \(0\le r<1\), and gives zero cost on an exact similarity when the support minimizes \(I\). A second sufficient condition follows from \((\sqrt U)'\le E\sqrt{D_{\rm shape}}/\sqrt{2L}\) and \(\int(k_s^2+k^4)ds\ge4E^2/L\). It recovers the projected-force criterion from the independent [tangent band proof](SignedBandAction.md). No bound for the accumulated positive cost on an arbitrary single orbit is currently proved here.

## A limitation of the integrated squared defect

Even a vanishing relative defect \(d/D\) and finite \(\int d/E\) do not force fourth-root growth by the scalar energy law, virial estimates and covariance estimate alone. Consider, for all sufficiently large \(t\),
\[
 L=t^{1/3},\quad E=t^{-1/12},\quad C=L',\quad D=-E',\quad
 \delta=t^{-1/6},\quad I=\frac{E^2}{D(1-\delta)},\quad d=\delta D .
\]
Then \(I\sim12t^{11/12}\) lies between \(L^2/(2E)\) and \(L^3/(4\pi^2)\), and \(U=t^{1/4}\to\infty\). In the residual covariance inequality the ratio of \((C-LE/I)^2\) to \(Bd\) tends to \(3/8\). Indeed \(C-LE/I=t^{-2/3}(1/4+\delta/12)\), \(B\sim2t^{-1/12}\), and \(d=t^{-5/4}/12\). All the stated scalar identities and inequalities hold on the time tail. One has \(d/D\to0\) and \(d/E=t^{-7/6}/12\), which is integrable. Meanwhile even the lower estimate \(J\ge4E^2/L\) gives \(\sqrt{Jd}\ge t^{-7/8}/\sqrt3\), which has infinite integral. The example supplies scalar data only. Whether an actual curve can support these asymptotics depends on additional geometric and evolution estimates.
