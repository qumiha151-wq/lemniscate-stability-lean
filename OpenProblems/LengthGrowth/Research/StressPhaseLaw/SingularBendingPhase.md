# The phase of singular bending at unbounded growth records

Consider any sequence of smooth closed immersed plane curves. Dilate each by its root-mean-square curvature and use the arclength \(s\) in those units. Write \(P_j=\sqrt{2E_j L_j}\), \(x=s/P_j\in\mathbb T=\mathbb R/\mathbb Z\). Assume \(P_j\to\infty\) and \(\langle F_j^2\rangle=\delta_j\le C_0\). These hypotheses hold on every sequence of strict product-growth times with \(E_j L_j\to\infty\), since then \(\delta_j<1/4\). The origins of fractional arclength may be chosen independently.

Use the stress direction \(e\), oscillator phase \((z,w)\in M\), and invariant orbit law \(\pi\) of [the stress phase identity](StressPhaseLaw.md). Define the bending probability \(\lambda_j\) on \(\mathbb T\times\mathbb S^1\times M\) by pushing \(k_j^2 dx\) forward under \(x\mapsto (x,e_j,z_j,w_j)\). At zeros of stress choose any measurable phase and direction; those points carry zero bending mass. Also put \(\mu_j=F_j^2 dx\). By compactness, pass to a joint weak limit \(\lambda,\mu\). Let \(\Lambda\) denote the \((x,e)\)-marginal of \(\lambda\), and let \(\pi_b=z^2\pi/\pi(z^2)\) be the bending-weighted rectangular phase law.

For every \(C^1\) test \(f(e,z,w)\), write \(f_b(e)=\int f(e,z,w)\,d\pi_b\). Define the signed measure \(R_f\) on fractional arclength by
\[
  R_f(B)=\int_{B\times\mathbb S^1\times M}
                         [f(e,z,w)-f_b(e)]\,d\lambda .
\]
Then \(R_f=r_f(x)\,dx\), with the quantitative local bound
\[
        |r_f(x)|^3\le C_f\frac{d\mu_{\rm ac}}{dx}(x)
                                      \quad\text{for almost every }x. \tag{1}
\]
In particular \(r_f\in L^3(\mathbb T)\). If \(N\subset\mathbb T\) has zero Lebesgue measure, then the restriction of \(\lambda\) above \(N\) equals \(\Lambda|_{N\times\mathbb S^1}\otimes\pi_b\). Thus all bending singular with respect to fractional arclength obeys the full sign and tangent-angle law, including at atoms. The limiting stress directions and concentration locations themselves may vary.

## Testing with a macroscopic weight

First \(\langle S\rangle\le C(C_0)\). In (2) of the stress phase note use \(H=1\) and the mean-zero phase test \(1-3z^4\). Its mean vanishes since \(V(zw)=(1-3z^4)/\sqrt2\). The low-stress contribution to \(\langle S\rangle\) is at most two, and \(3S z^4\le3S z^2=3k^2/2\). This gives the assertion and also bounds \(\langle\sqrt S\rangle\).

Multiply the periodic primitive \(\sqrt S\chi(S/H^2)G\) by a smooth real \(b(x)\). Differentiating \(b(s/P_j)\) produces an extra term bounded in arclength average by \(C_f\|b'\|_\infty/P_j\). Choose \(\psi=2z^2(f-f_b)\), whose orbital mean vanishes. The removed low-stress contribution is bounded using \(S\le2H^2\). Cauchy–Schwarz on the high-stress force error gives
\[
 \left|\int b(x)[f-f_b]\,d\lambda_j\right|
 \le C_f\left(
 H^2\int |b|\,dx+
 H^{-1}\Big(\int |b|\,dx\Big)^{1/2}
          \Big(\int |b|\,d\mu_j\Big)^{1/2}
 +P_j^{-1}\|b'\|_\infty\right).                                      \tag{2}
\]
Here and below \(C_f\) can depend on the fixed force bound \(C_0\). Taking the subsequential limit with \(H,b\) fixed removes the last term. For an interval \(I\) and any smooth \(b\) supported in its interior with \(|b|\le1\), the remaining bound is at most \(C_f[H^2|I|+H^{-1}\sqrt{|I|\mu(I)}]\). Optimize over \(H>0\) and take the supremum over these tests to get
\[
                 |R_f|(I^\circ)\le C_f |I|^{2/3}\mu(I)^{1/3}.
\]
Shrinking intervals show that \(R_f\) has no atoms. For any Lebesgue-null set cover it by an open set of arbitrarily short length; on the at most countably many interval components, apply the estimate to compact subintervals and pass upwards. Hölder summation gives \( |R_f|(O)\le C_f |O|^{2/3}\mu(O)^{1/3}\), hence \(R_f\ll dx\). Lebesgue differentiation of the two measures in the interval inequality now gives (1).

For each Lebesgue-null set \(N\), \(R_f(B)=0\) for all Borel \(B\subset N\). Thus integration of \(f(e,z,w)\) over any such \(B\) equals integration of its orbital average against \(\Lambda\). Continuous functions on the compact phase–direction space are uniformly approximated by \(C^1\) functions. The product testing identity then characterizes the measures and proves the asserted factorization. The same argument using (1) shows exact phase mixing above every Borel set on which the absolutely continuous density of \(\mu\) vanishes, after separating any singular part of \(\lambda\).

The estimate concerns fractional arclength on each slice. Its null sets are different from null sets of the spatial image in the plane. In particular bending concentrated at a single rescaled ambient point may still be spread diffusely over fractional arclength. Concentration in material labels, and diffuse high-cell sequences satisfying the same phase law, remain possible.
