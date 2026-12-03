# A nonlinear true-flow bound on the first 22 published time intervals

The regular closed initial immersion is the exact closure root used in the angular trajectory certificate. Through the first 22 intervals, its smooth free elastic flow in the same equiarclength angle gauge obeys

\[
 \sum_{k\in\mathbb Z}(1+|k|/128)|\widehat{\theta-\theta_*}(k)|<7.719\,10^{-5}.
\]

Here the star denotes the appropriate piece of the published dyadic angular path. The last covered normalized time is exactly \(49456082923378/9671406556917033397649408\), approximately \(5.114\,10^{-12}\). Through this time the vertical position of the actual flow differs pointwise from the vertically integrated reference by less than 0.003106 in the common angular parameter. At the end of interval 15 (zero-based indexing) the weighted angular bound is already below \(1.875\,10^{-7}\). The later separation window begins near normalized time 0.0011. Propagation to that window remains open.

The audit program restores the previously published 681 coefficient arrays and recomputes the 22 estimates, including all spatial frequencies and all times within each stated interval. Use `python replay_prefix.py` with the numerical environment in requirements.txt.

## Weighted Fourier estimate

Write \(D=\partial_x^{-1}\) with zero-mean output, \(v=\theta_{*,x}\), \(w=\theta_{*,xx}\), \(S=128\), and \(W(f)=\sum_k|\widehat f(k)|\). The normalized angle equation reads

\[
 \partial_\tau\theta=-\partial_x^4\theta+N(\theta),\qquad
 N(\theta_*)=-\tfrac52v^2w+vD(w^2-v^4/2).
\]

For the error \(e=\theta-\theta_*\), put \(E=\sum(1+|k|/S)|e_k|\) and \(P=\sum k^4(1+|k|/S)|e_k|\). The derivative of the nonlinearity acts on a variation \(z\) by

\[
 DN[z]=A z_x+B z_{xx}+2vD(wz_{xx}-v^3z_x),\quad
 A=D(w^2-v^4/2)-5vw,\quad B=-5v^2/2.
\]

For any of these coefficient fields \(g\), let \(g_k^+\) be the joint-in-time upper bound for the absolute coefficient, and let \(g_0^*=\sum g_k^+,\ g_1^*=\sum |k|g_k^+\). For the input frequency \(j\ge0\), an upper bound for the weighted absolute Fourier column sum of \(vD(g\,\cdot)\) is

\[
 C_g(j)=\frac{(v_0^*+v_1^*/S)\sum_{r\ne0}g^+_{r-j}/|r|+v_0^* g_0^*/S}{1+j/S}.
\]

This follows first by summing the convolution with \(v\), using \(|k|\le|k-r|+|r|\), then dividing by the weight of the input. The signs of Fourier columns are paired by real symmetry. A growth bound \(\mu\) after reserving \(P/8\) exceeds the supremum, for all nonnegative integer \(j\), of

\[
 -7j^4/8+j(A_0^*+A_1^*/(S+j)+2C_{v^3}(j))
 + j^2(B_0^*+B_1^*/(S+j)+2C_w(j)).
\]

The verifier encloses the center and radius of each full Fourier coefficient uniformly in normalized time. Signed complex polynomial convolutions use FLINT integer arithmetic. At common scale \(2^{48}\), two product balls of centers \(a,b\) and modewise radii \(e,f\) have convolution radius bounded by \((|a|+e)*f+e*|b|\). Coordinate rounding adds two integer units per complex coefficient. The finite sum with reciprocal weights uses denominators rounded upward at scale \(2^{40}\). Beyond the enumerated cutoff each reciprocal is at most \(1/(j-m)\) for coefficient support \([-m,m]\). The resulting positive upper bound after division by \(j^4\) decreases beyond that cutoff. Binary64 operations on nonnegative reductions are inflated by \(1+10^{-8}\), and the subtractive column calculation uses a separate \(10^{-10}j^4\) allowance.

## Nonlinear bootstrap

Hölder's inequality gives \(W(\partial_x^d e)\le S E^{1-(d-1)/4}P^{(d-1)/4}\) for \(1\le d\le5\). The expression for \(N\) is a sum of three ordered monomials with derivative order lists \((1,1,2),(1,2,2),(1,1,1,1,1)\). In their Taylor remainders each monomial contains at least two factors of \(e\). To bound its weighted norm, bound its Wiener norm and add its first derivative's Wiener norm divided by \(S\). Apply the product rule and commute differentiation with \(D\), which has Wiener norm at most one. The program enumerates all choices of the error factors and, for the weighted part, of the differentiated factor. The largest sum of \(d-1\) over error factors is three. Under \(E\le r\), this bounds the remainder by

\[
 E\sum_{b=0}^3 a_b(P/E)^{b/4}.
\]

At \(E=0\) use continuity. Each \(a_b\) records the complete absolute coefficient and \(r^{n-1}\) for terms containing \(n\) error factors. For \(b>0\) put \(\beta=b/4\). Maximizing \(a_b x^\beta-x/32\) over \(x\ge0\) yields \((1-\beta)a_b(32\beta a_b)^{\beta/(1-\beta)}\). The sum of these three maxima and \(a_0\) is \(\nu(r)\). Hence on each smooth slab

\[
 E'+P/32\le(\mu+\nu(r))E+\|R\|_{1,S},
\]

in the upper derivative sense, where \(R\) is the reference defect. For smooth solutions the weighted Fourier sums are absolutely convergent. The coefficientwise upper derivative inequality follows equivalently by integrating each mode first and summing the absolutely convergent majorants. Up to the first exit, the upper bound is \(\exp[(\mu+\nu(r))h](E_{\rm in}+\eta)\), where \(\eta\le(1+5K/S)\int W(R)\) for Fourier cutoff \(K\). Each recorded upper bound is strictly below its trial radius. At a jump the published \(W\) and \(X=\sum (1+k^2)|e_k|\) bounds contribute at most \(W+\sqrt{WX}/S\), by Cauchy–Schwarz. The first such jump includes the uncertainty in the true closure root.

## Position and clock

Integrating the dissipative inequality gives \(I=\int P\le32(E_{\rm in}+h(\mu+\nu)E_{\max}+\eta)\). In the notation \(F=S E_{\max}\), the integrals of \(W(e_{xx})\) and its square are at most \(W_1=S(hE_{\max})^{3/4}I^{1/4}\) and \(W_2=S^2 E_{\max}^{3/2}(hI)^{1/2}\). If \(V\) and \(W_*\) bound the reference Wiener norms of \(v,w\), the time integral of the Wiener error in \(H=w^2-v^4/2\) is at most

\[
 d_H=2W_*W_1+W_2+2(V+F)^3hF.
\]

Add these bounds across the slabs to obtain the log-scale error \(L\) since \((\log\rho)'=-\langle H\rangle\). Both integrated scales are continuous. For \(U=DH-vw\), use \(U_0=VW_*+W_*^2+V^4/2\) and \(d_U=(V+F)W_1+hW_*F+d_H\). With \(q\) an upper bound for the reference scale, the continuous vertical-center error increases by at most

\[
 q\{e^L[d_U+h U_0 E_{\max}]+hU_0(e^L-1)\}.
\]

This is the comparison of \(C'=\rho\langle U\sin\theta\rangle\). The periodic primitive satisfies \(\|Df\|_\infty\le(\sum_{k\ne0}k^{-2})^{1/2}\|f\|_{L^2(dx/2\pi)}<2\|f\|_\infty\). The position error in \(C+\rho D(\sin\theta)\) is therefore bounded by the accumulated center error plus \(2q[(e^L-1)+e^L E_{\max}]\). The physical clock has derivative \(\rho^4\), giving a cumulative discrepancy at most \(\sum hq^4(e^{4L}-1)\). Finite scale and finite physical time also allow continuation through all the stated normalized intervals using the smooth physical flow. All quoted comparisons use a common normalized time.
