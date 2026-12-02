# A fifth-power lower bound for the width of free elastic flow

Let \(X\) be a closed immersed plane curve, \(s\) arclength and \(k\) signed curvature. Write
\[
F=k_{ss}+\tfrac12 k^3,\qquad D=\int F^2\,ds,\qquad E=\tfrac12\int k^2\,ds,\qquad \delta=2^{-160}.
\]
A strip of half-width \(r\) is the closed region between two parallel lines at distance \(2r\). Its center line and orientation may be chosen freely.

**Static inequality.** Every closed unit-speed curve contained in a strip of half-width one satisfies \(D\ge\delta\). More generally, whenever a physical slice at time \(t\ge0\) fits in a strip of half-width \(r>0\),
\[
r^5D(t)\ \ge\ \delta .
\]
The constant is independent of the length, bending energy, turning number and covering multiplicity. [Unit strip](../../LengthGrowth/ActualFlow/StripFifthPower.lean) · [Physical rescaling](../../LengthGrowth/ActualFlow/FifthRootWidthFlow.lean)

**Consequences along the flow.** Let the curve evolve by the smooth forward normal free elastic flow. For each fixed \(A>0\) and \(s_0>0\), let \(H_A\) be the set of \(t>s_0\) at which the curve fits in some strip of half-width \(A t^{1/5}\). Then
\[
\int_{H_A}\frac{dt}{t}<\infty .
\]
Moreover, every sufficiently late interval \([s,2s]\) contains a time \(u\) for which **no strip** of half-width \(A u^{1/5}\) contains the curve. The same \(u\) works for every direction and every center line. The starting time beyond which this holds may depend on \(A\) and on the solution. [Thin times and doubling intervals](../../LengthGrowth/ActualFlow/FifthRootWidthFlow.lean)

## Proof of the static inequality

Rotate coordinates to make the strip horizontal and choose a point \(X(s_*)\) maximizing the horizontal coordinate. Its unit tangent is vertical. Over the next four units of arclength the total change of height has magnitude at most two. Applying the mean value theorem to the height and then to the vertical tangent component gives an arclength \(u\) within this interval at which \(|k(u)|\ge1/8\). [Supporting point and curvature bound](../../LengthGrowth/ActualFlow/StripForceWindow.lean)

Assume \(D<\delta\). The periodic virial bound \(1\le DL^5\), with \(L\) the length, ensures \(L\ge131072\). Thus any arclength window of size at most \(131072\) costs at most one full period of squared force. Cauchy–Schwarz gives \(\int |F|\,ds\le 2^{-30}\) on each such window. The elastic stress \(\mathcal S=(k^2/2)T+k_sN\) satisfies \(\mathcal S_s=FN\), so its oscillation on the same window is also at most \(2^{-30}\). Write \(S=\mathcal S(s_*)\) and \(m^2=|S|\). The nearby curvature lower bound and \(|k|^2\le2|\mathcal S|\) give \(m\ge1/20\). [Stress and force estimates](../../LengthGrowth/ActualFlow/StripForceWindow.lean)

On both adjacent arcs of length \(65536\), the stress differs from \(S\) by at most \(m^2/4096\). On either arc \(I=[a,b]\), the identity
\[
(kk_s)_s=|\mathcal S|^2+kF-\tfrac34 k^4
\]
and the endpoint bounds on \(k\) and \(k_s\) give \(Q=\tfrac12\int_I k^2\,ds\ge2048m^2\). Also, for the oriented chord \(\Delta X=X(b)-X(a)\),
\[
|\Delta X\,\overline{S}-Q|
 \le |I|\sup_I|\mathcal S-S|+|k(b)-k(a)|.
\]
Consequently each of the two oriented chords is within \(256\) of \(qS/m^2\) for some \(q\ge2048\). [Local bending estimate](../../LengthGrowth/ActualFlow/StripLocalVirial.lean) · [Chord estimate](../../LengthGrowth/ActualFlow/StripForceChords.lean)

The forward chord has nonpositive horizontal component, and the chord ending at \(s_*\) has nonnegative horizontal component. These signs and the two error bounds force \(|\operatorname{Re}(S/m^2)|\le1/8\). The forward chord's vertical component has magnitude at most two, which forces \(|\operatorname{Im}(S/m^2)|\le258/2048\). This contradicts \(|S/m^2|=1\). Scaling a physical slice by \(r^{-1}\) sends a strip of half-width \(r\) to a unit strip and its dissipation to \(r^5D(t)\), proving the general inequality. [Two-chord contradiction](../../LengthGrowth/ActualFlow/StripFifthPower.lean) · [Scaling on the actual parametrized curve](../../LengthGrowth/ActualFlow/FifthRootWidthFlow.lean)

## Proof of the time estimates

The energy identity gives \(\int_s^t D(v)\,dv=E(s)-E(t)\). Choose \(u\in[s,t]\) minimizing \(D\). For every positive half-width \(r\) of a strip fitting the curve at that single time,
\[
\delta(t-s)\ \le\ r^5\bigl(E(s)-E(t)\bigr).
\]
At any time in \(H_A\), the static estimate gives \(1/t\le 2^{160}A^5D(t)\). The exceptional set lies in the measurable set where this last bound holds, and the integral of \(D\) on every positive time tail is finite. This proves the claimed logarithmic integrability. Finally, if the selected time \(u\in[s,2s]\) admitted a strip of half-width \(A u^{1/5}\), then \(\delta\le 2A^5(E(s)-E(2s))\). The energy has a finite limit as \(s\to\infty\), so the right side tends to zero. [Interval estimate and its consequences](../../LengthGrowth/ActualFlow/FifthRootWidthFlow.lean)

The optimal growth exponent for the length of an unrestricted closed flow remains open. The earlier sixth-root width estimate used the energy-dependent product \(ED\). [Earlier width estimate](WidthAndGrowth.md)

