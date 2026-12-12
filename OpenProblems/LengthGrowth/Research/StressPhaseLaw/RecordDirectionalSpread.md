# Bending cannot be collinear at a growth record

For every \(C_0<\infty\) there is \(\eta(C_0)>0\) with the following property. If a smooth closed planar immersion satisfies \(DL^2/(8E^3)\le C_0\), then its bending probability \(\nu=k^2 ds/(2E)\) satisfies, simultaneously for all unit vectors \(v\),
\[
              \eta(C_0)\le \int (v\cdot T)^2\,d\nu
                                    \le 1-\eta(C_0).                  \tag{1}
\]
Here \(E=\int k^2ds/2\) and \(D=\int(k_{ss}+k^3/2)^2ds\). In particular the same universal positive gap \(\eta(1/4)\) works at **every** strict growth time of \(EL\) on every smooth closed free elastic flow. No angular chart, initial energy ceiling, or small parameter is assumed.

## Tail and finite-scale portions

Use the same spatial units as in [the stress phase law](StressPhaseLaw.md), so \(P=\sqrt{2EL}\ge 2\pi\), \(\langle k^2\rangle=1\), and \(\langle F^2\rangle\le C_0\). Write \(b=\langle k^2(v\cdot T)^2\rangle\), \(S=|\mathbf S|\). The high-stress cutoff version of the tensor estimate gives
\[
 \tfrac25\langle \chi(S/H^2) k^2\rangle \le b+C_1\sqrt{C_0}/H.
\]
Choose \(H\ge1\), depending on \(C_0\) alone, large enough that the second term is at most \(1/40\). If \(b\ge1/40\), the required lower bound already holds. Otherwise the bending mass at \(S\ge 2H^2\) is at most \(1/8\). The mass at \(|k|<1/2\) is at most \(1/4\). Therefore
\[
 G=\{s:S(s)\le2H^2,\ |k(s)|\ge 1/2\}
\]
carries bending mass at least \(5/8\). On \(G\), \(k^2\le4H^2\), so it occupies at least \(5/(32H^2)\) of the arclength period.

The arclength average over all centers \(s\) of \(\int_{s-1}^{s+1}F^2\) equals \(2\langle F^2\rangle\). Choose \(K\ge1\) so that \(2C_0/K\le 5/(64H^2)\). At least a fraction \(5/(64H^2)\) of all centers then lie in \(G\) and have \(\int_{s-1}^{s+1}F^2\le K\). On the unit neighborhood of each retained center, the stress derivative \(\mathbf S_s=FN\) and Cauchy–Schwarz imply \(S\le 2H^2+\sqrt K=:B\). Hence \(|k_s|\le B\). With \(r=\min(1,1/(4B))\), the curvature has constant sign and \(|k|\ge1/4\) on \([s-r,s+r]\). The unwrapped tangent angle is monotone there and traverses an interval of size at least \(r/2\).

Writing \(d\theta=k\,ds\) and choosing angle zero along \(v\), each retained neighborhood satisfies
\[
 \int_{s-r}^{s+r}k^2(v\cdot T)^2\,ds\ \ge\
 \tfrac14\inf_a\int_a^{a+r/2}\cos^2\theta\,d\theta
       =\frac{r/2-\sin(r/2)}{8}>0 .
\]
The equality follows by integrating \(\cos^2\) and optimizing the phase. Fubini over the full period now gives
\[
 2r\,b\ \ge\ \frac{5}{64H^2}\frac{r/2-\sin(r/2)}8 .
\]
This positive quantity and \(1/40\) give a lower bound depending only on \(C_0\). Applying it to the perpendicular direction gives the upper bound in (1).

For the flow, \((EL)'=E L'-LD\) and \(L'\le\sqrt{2ED}\). A strictly increasing product forces \(DL^2<2E^3\). This proves the application at \(C_0=1/4\). Consequently any putative unbounded product on one trajectory must have arbitrarily high strict growth records carrying uniformly two-dimensional bending directions, even when the normalized dissipation on those records stays bounded away from zero. Conversely, if the smaller eigenvalue of the bending-weighted tangent matrix tends to zero along every sequence of high strict global growth records, the product is bounded and the existing length–energy criterion yields \(L(t)=O(t^{1/4})\).

This is an obstruction to a proposed form of concentration. Thin return paths and stationary rectangular waves can carry two-dimensional bending directions even when their macroscopic positions collapse. Spatial collapse by itself therefore gives no contradiction with (1).
