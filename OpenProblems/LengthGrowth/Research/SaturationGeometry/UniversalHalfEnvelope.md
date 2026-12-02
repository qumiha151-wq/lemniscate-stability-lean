# An integrable upper-endpoint scale that every closed free elastic flow undershoots

There exists a single smooth positive nonincreasing function \(w(t)\), \(t\ge1\), with
\[
 w(t)\to0,\qquad w(bt)/w(t)\to1\ \ (b>0),\qquad
 \int_1^\infty w(t)^2\,dt/t<\infty,
\]
such that **every** smooth global closed planar free elastic flow satisfies
\[
            \liminf_{n\to\infty}
            \frac{L(2^n)}{2^{n/2}w(2^n)}=0 .                         \tag{1}
\]
The scale is chosen independently of the initial curve. It is specified through the uniform modulus in the previously proved geometric slow-window theorem, which currently has no explicit rate. The scalar energy, secant, turning, and dilation inequalities by themselves admit \(L(t)=\sqrt t\,w(t)\) for all large \(t\). Thus (1) separates actual curve motion from those scalar estimates. The quarter-power upper bound for all times remains open.

## Physical windows and a cost modulus

Write \(E=\tfrac12\int k^2 ds,\ D=-E'=\int(k_{ss}+k^3/2)^2 ds\). The actual length speed satisfies \((L')^2\le2ED=-(E^2)'\). On a physical window \(s<u\), put
\[
 T=4E(s)^2(u-s)/L(s)^2,\qquad
 Z=(u-s)(E(s)^2-E(u)^2)/L(s)^2 .
\]
For each \(M>0\) there exists a finite \(A(M)\) such that
\[
 T\ge A(M),\quad L(u)\ge 2L(s)\quad\Longrightarrow\quad Z\ge M.     \tag{2}
\]
Otherwise windows on possibly different flows have \(T\to\infty\), length at least doubled, and \(Z<M\). For \(r=E(u)/E(s)\), the identity \(T(1-r)=4Z/(1+r)\) bounds the slow-window action. The physical slow-window theorem then implies \(L(u)/L(s)\to1\). This proves (2) with a universal modulus. The simpler scalar secant, used throughout below, is \(E(s)^2-E(u)^2\ge [L(u)-L(s)]^2/(u-s)\). [Zero flux on slow physical windows](SlowWindowLengthRigidity.md)

## A scale on logarithmic time

Write \(v=\log_2t\). For integers \(j\ge4\) take recursively positive integers
\[
 N_j\ \ge\ \max\{2^j,A(j^{12}),8N_{j-1}\},\qquad a_j=(j\sqrt{N_j})^{-1}.
\]
At the initial index omit the previous length. Construct a nonincreasing piecewise-linear function \(h(v)\). Give it a constant segment of integer length \(N_j+2\) and value \(\log a_j\); between consecutive segments let it decrease linearly to \(\log a_{j+1}\) in \(\lceil j\log(a_j/a_{j+1})\rceil\) units. Start at \(v=0\) and extend constantly to its left. On that transition the absolute slope lies between \(1/(2j)\) and \(1/j\) since \(\log(a_j/a_{j+1})>1\). Define \(w(t)=\exp[(h*\phi)(\log_2t)]\) using a nonnegative smooth unit-mass mollifier supported in \([-1/4,1/4]\). For each \(j\) there remains an exact block of \(N_j\) consecutive unit intervals with integer boundaries on which \(w=a_j\).

The slopes tend uniformly to zero in the tail. Hence \(w\) is slowly varying, \(t w'(t)/w(t)\to0\), and \(w(t)\to0\). The unsmoothed constant segments contribute \(\sum (N_j+2)a_j^2<\infty\) to the integral in \(v\). The transition after block \(j\) contributes at most \(j a_j^2\), also summable. Convolution of \(h\) changes its values by a uniformly bounded amount, so \(\int w(t)^2dt/t<\infty\).

## Every curve undershoots the scale on every sufficiently late block

Put \(x_n=2^{-n/2}L(2^n)\) for \(n\ge0\). Then \(K=\sum x_n^2<\infty\). Indeed \(d_n=2^{-n/2}[L(2^{n+1})-L(2^n)]\) satisfies \(\sum d_n^2\le E(1)^2\) by summing the scalar secant. For \(\alpha=2^{-1/2}\), \(x_{n+1}=\alpha(x_n+d_n)\). Iteration and the summable geometric convolution kernel give the claimed square summability.

Fix a flow and \(\varepsilon>0\). Suppose \(x_n\ge\varepsilon a_j\) at every integer of one block with \(j\) arbitrarily large. Call a starting integer admissible if \(x_n\le j^2a_j\). In the entire block at most
\[
                  K/(j^4a_j^2)=KN_j/j^2
\]
integers are inadmissible. Write \(N=N_j,\ m=\lceil6\log_2j\rceil\), so \(j^6\le2^m\le2j^6\). In each of the first and last thirds of the block one can select at least \(N/(8m)\) disjoint integer intervals \([n,n+m]\) with admissible starts and both ends in the same third. Indeed at least \(N/4\) candidate starts remain there after discarding the last \(m\) integers of the third and all inadmissible starts, for sufficiently large \(j\). Selecting candidates from left to right and removing the next \(m\) starting positions gives the assertion. Shared endpoints are harmless.

On each selected physical window \([s,u]=[2^n,2^{n+m}]\), the lower bound on \(x_{n+m}\) and the upper bound on \(x_n\) give
\[
 L(u)\ge2L(s),\qquad L(u)-L(s)\ge \tfrac\varepsilon2a_j\sqrt u
\]
for large \(j\), since \(2^{m/2}\ge j^3\). Each selected window in the last third costs at least \(\varepsilon^2a_j^2/4\) in squared energy by the scalar secant. Thus for every selected start in the first third,
\[
 E(s)^2\ge\frac{\varepsilon^2N a_j^2}{32m},\qquad
 T=\frac{4E(s)^2(2^m-1)}{x_n^2}
 \ge\frac{\varepsilon^2N(2^m-1)}{8m j^4}\ge N
\]
eventually. Now \(N\ge A(j^{12})\) and (2) give \(Z\ge j^{12}\) on every selected window in the first third. Its squared energy loss is at least
\[
       \frac{j^{12}x_n^2}{2^m-1}\ge\tfrac12\varepsilon^2 j^6a_j^2 .
\]
Summing only these disjoint early windows forces a squared energy loss of at least \(\varepsilon^2j^4/(16m)\) on one block. It eventually exceeds the entire \(E(1)^2\). Therefore every sufficiently late block contains an \(n\) with \(x_n<\varepsilon a_j\). This proves (1) for each initial curve and every \(\varepsilon>0\).

## Scalar comparison and the regularly varying endpoint

For the same \(w\), set \(L_0(t)=\sqrt t\,w(t)\) and \(E_0(t)^2=1+\int_t^\infty L_0'(r)^2dr\). The integral is finite because \(t w'/w\to0\) and \(\int w^2dt/t<\infty\). With \(D_0=-E_0'\) the speed equality \(L_0'^2=2E_0D_0\) holds. Also \(E_0L_0\to\infty\), and \(D_0L_0^3/E_0^2\to\infty\) because \(L_0'\sim w/(2\sqrt t)\) and \(\sqrt t\,w^5\to\infty\). The last limit follows directly from \(\log w=o(\log t)\). Thus the usual lower bounds \(E_0L_0\ge2\pi^2\) and \(D_0\ge4\pi^2 E_0^2/L_0^3\) both hold eventually. This construction serves only as the scalar comparison.

On a hypothetical actual flow with \(L(t)=\sqrt t\,b(t)\) for *any* positive slowly varying \(b\), there are also the quantitative asymptotics
\[
 \frac{E(t)^2-E(2t)^2}{b(t)^2}\to\infty,\qquad
 \frac{E(t)^2-E_\infty^2}{\int_t^\infty b(s)^2ds/s}\to\infty .     \tag{3}
\]
For fixed \(q\), the next \(q\) disjoint dyadic windows starting at \(t\) each cost at least \(((\sqrt2-1)^2+o(1))b(t)^2\) by their scalar secants. Letting \(q\) be arbitrarily large shows \(E(t)^2/b(t)^2\to\infty\). The window \([t,2t]\) has \(T\to\infty\) and \(L(2t)/L(t)\to\sqrt2\). The proof of (2) works for any prescribed ratio greater than one, so the first limit follows. The second follows by summing over all dyadic windows after \(t\). In detail, \(\int_s^{2s} b(r)^2dr/r\sim(\log2)b(s)^2\) by uniform convergence for slowly varying functions on \([1,2]\); the required measurability holds because the length is smooth. The secant already guarantees finiteness of the integral. The estimates allow \(E_\infty=0\) and \(E_\infty>0\).

Lean verifies a finite dyadic Hardy bound directly from the physical normal flow, the physical cost identity, the late-window scalar lower bound and the finite sum of early window costs. The slow-window compactness theorem, the construction of the common scale, the selection of admissible windows and the limiting conclusions use the written proofs. [Lean statements](../../LengthGrowth/ActualFlow/EndpointHalfEnvelope.lean)
