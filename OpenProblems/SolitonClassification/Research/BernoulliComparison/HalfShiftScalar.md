# Scalar proof of the half-period estimates

The theorem `ClosedSimilarity.HalfShift.scalar_closure` in [HalfShiftClosure.lean](../../SolitonClassification/HalfShiftClosure.lean) checks the final inequalities in [the half-period symmetry proof](HalfShiftSymmetry.md) and [the high-frequency energy argument](HalfShiftEnergy.md). It is a theorem about real-valued data. It still requires the analytic estimates on a curve as hypotheses.

Use normalized integration on $[0,2]$. Write $m$ for the even-frequency angle, $p=m'$, $P=\|p\|$, $w=p-p_{[2]}$, $W=\|w\|$ and $u=w/W$ when $W>0$. The `m` field of the Lean data denotes the norm $\|m\|$.

## What Lean derives

* [HalfShiftFrequency.lean](../../SolitonClassification/HalfShiftFrequency.lean) uses the closure inequality to bound the sine coefficient by $0.183P$. If the absolute cosine coefficient $c$ were at least $0.592P$, the angle estimate would give $\|m\|\le0.117P+0.16(c-0.592P)$. The signed-area inequality and the potential estimate would then give opposite signs in the mean equation. Thus for $P>0$ we have $W>0$, $\|p_{[2]}\|\le0.79W$, $P\le1.275W$ and $\|m\|\le0.150W$.
* [HalfShiftTranslation.lean](../../SolitonClassification/HalfShiftTranslation.lean) bounds the change of the reference span using the Gram determinant. The translation test then gives $|h|<0.20$.
* [HalfShiftSupport.lean](../../SolitonClassification/HalfShiftSupport.lean) bounds the first harmonic of the vertical product by $0.214W$. Combining the squared mean and the two squared primitive norms gives an upper bound of $(0.095W)^2$. The nonlinear error costs at most $0.001W$. Consequently $\|H_{\mathrm e}\|^2+\|Q_{\mathrm o}\|^2\le(0.096W)^2$.
* [HalfShiftProjection.lean](../../SolitonClassification/HalfShiftProjection.lean) proves independence from the second-harmonic error bound. With $s=\|\Pi u\|$, $D=\|u-\Pi u\|$ and $r^2=(0.563\alpha)^2+(0.154\beta)^2$, it proves $D>0$, $r\le1.51sD$ and $D^2+1.50r^2\le1.431$. Keeping the factor $D$ in the expressions gives
$$
 0.051(0.563|\alpha|)+0.096\sqrt{D^2+1.50(0.154\beta)^2}\le0.126 .
$$
* [HalfShiftGap.lean](../../SolitonClassification/HalfShiftGap.lean) solves the two coupled Euler tail inequalities. It checks the polynomial bound on the reference pairing, the passage from the quartic to the quadratic norm bound, and the energy estimate
$$
 -\langle F,u\rangle\ge W(78.28-80.11g+123.8g^2)>65.3W .
$$

The final module applies Cauchy–Schwarz to the two support coordinates and combines the two projected force tests. For $P>0$ it proves $|\langle F,u\rangle|<63W$, contradicting the energy estimate. Thus $P=\|m\|=0$. Given the vanishing second harmonic of $j C_{\mathrm e}+b Q_{\mathrm e}$ in this case, the theorem yields $j=b=0$ and the vanishing vertical coordinate of the center.

## Remaining analytic inputs

The data structures specify the assumptions in full. They include the Fourier decomposition and closure bounds, the signed-area and potential error bounds, the primitive estimates before combination, and the projection and orthogonality identities. The energy inputs include the harmonic estimates on individual products, the quartic bound and the tested equation. The correlation in the perturbation bound may be taken to be the positive part of the reference pairing. The Gram estimate uses the distance to the reference span. The second-harmonic error bound is needed for both the projected test and the final vanishing combination.

Constructing these data from a smooth similarity profile remains open in Lean. The [verification record](HalfShiftScalarVerification.json) covers the six new modules, the project import and the cumulative axiom audit.
