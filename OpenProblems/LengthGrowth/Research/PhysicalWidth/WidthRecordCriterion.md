# A strip-width condition implying a fourth-root upper bound for length

Consider a smooth forward normal free elastic flow of closed immersed plane curves. Write \(E(t)=\frac12\int k^2\,ds\), \(L(t)\) for the length, \(D(t)=\int(k_{ss}+k^3/2)^2\,ds\), and \(U(t)=E(t)L(t)>0\). A strip of half-width \(r\) is bounded by parallel lines at distance \(2r\). At a record time \(t>0\), \(U(t)=\max_{0\le s\le t}U(s)\), with ties allowed.

At every \(t>0\) with \(U'(t)\ge0\), and in particular at every positive record time, each strip containing the curve satisfies
\[
                   (E(t)r)^5\ \ge\ 2^{-161}U(t)^2.
\]
The center and direction of the strip are arbitrary. All quantities in this inequality are invariant under dilation after taking the indicated products. [Normalized width bound](../../LengthGrowth/ActualFlow/WidthAtProductRecords.lean)

**Conditional fourth-root growth.** Suppose there exist constants \(K\) and \(b<2^{-161}\) such that, at every positive record time for which \(U(t)>K\), the curve fits in at least one strip satisfying
\[
                   (E(t)r)^5\ \le\ b\,U(t)^2 .
\]
Then \(U(t)\le\max\{U(0),K\}\) for every \(t\ge0\). In particular some solution-dependent \(C>0\) satisfies
\[
                   L(t)\ \le\ C(1+t)^{1/4}\qquad(t\ge0).
\]
It suffices to assume the strip inequality at all positive times with \(U(t)>K\); checking it at the record times alone is enough. Both the positive half-width and the strip itself may depend on time. [Explicit product cap](../../LengthGrowth/ActualFlow/WidthAtProductRecords.lean) · [All high-product times](../../LengthGrowth/ActualFlow/SubcriticalWidthQuarterGrowth.lean)

**Subcritical power criterion.** The same conclusion follows if for some \(M>0\), \(\alpha<2/5\), and all sufficiently high positive records there is a containing strip satisfying \(E(t)r\le M U(t)^\alpha\). Indeed \(M^5 U^{5\alpha-2}\to 0\) as \(U\to\infty\). Thus for sufficiently high records this hypothesis implies the strict coefficient criterion, for example with \(b=2^{-162}\). At the exponent \(2/5\) the coefficient criterion itself applies whenever \(M^5<2^{-161}\). [Subcritical exponent theorem](../../LengthGrowth/ActualFlow/SubcriticalWidthQuarterGrowth.lean)

## Proof

The static fifth-power estimate gives \(r^5D(t)\ge2^{-160}\) on every fitting slice. At a positive time with \(U'\ge0\), the identity \(U'=EL'-LD\) gives \(LD\le EL'\). The length-rate estimate \((L')^2\le2ED\) then implies \(DL^2\le 2E^3\), with \(D=0\) immediate. The same dissipation inequality holds at a positive record by the left derivative of \(U\). Multiplying the two estimates gives
\[
2^{-160}L^2 \le r^5DL^2 \le 2r^5E^3.
\]
Multiplication by \(E^2/2\) proves the normalized width bound. [Static fifth-power estimate](FifthPowerWidth.md) · [Record dissipation estimate](../../LengthGrowth/ActualFlow/MacroscopicTurningRecords.lean)

If \(U(t)>\max\{U(0),K\}\) at any time, continuity supplies a maximizer on \([0,t]\). Its time is positive, its product exceeds \(K\), and it is a record. The postulated narrow strip there would give \(2^{-161}U^2\le bU^2\), contradicting the strict gap since \(U>0\). The established equivalence between bounded \(EL\) and fourth-root length growth gives the length estimate. The geometric hypothesis on high-product records remains to be established for an arbitrary flow. [Product–growth equivalence](../../LengthGrowth/ActualFlow/GrowthEquivalence.lean)

