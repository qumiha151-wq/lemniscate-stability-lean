# Reflection on a centered returning arc

The Lean entry point is `ClosedSimilarity.ClosedUnitFrenetCurve.rotation_odd_reduction` in [RotationOddPhysical.lean](../../SolitonClassification/RotationOddPhysical.lean). It starts with a physical curve, the equation $F=-aP-bQ$, a centered inflection and $U\le36\pi$. Here $P,Q$ are the normal and tangential supports relative to the center, as in [the return arc estimates](RotationReturn.md). The angular coefficient $b$ is arbitrary.

Write $[l,r]$ for the half-period and $d=r-l$. Subscripts $\mathrm e,\mathrm o$ denote even and odd parts under $s\mapsto l+r-s$. Set
$$
 \theta(s)=\int_l^s k,\qquad m=\theta_{\mathrm e},\qquad p=k_{\mathrm o}=m',\qquad
 M=\int m^2-\frac1d\left(\int m\right)^2,\qquad K=\int p^2.
$$
All unmarked integrals are over $[l,r]$. The unconditional part of the theorem proves
$$
 \int F_{\mathrm o}^2\le (2.71ad/2)^2 M,\qquad M=0\ \Longrightarrow\ b=0.
$$

## Support differences

[RotationReflection.lean](../../SolitonClassification/RotationReflection.lean) integrates the support equations from both endpoints. With $J(s)=l+r-s$, the two angles in the integrands are $A=\theta(s)-\theta(t)$ and $B=\theta(Js)-\theta(Jt)$. The squared length of the pair
$$
 \left(\frac{\cos A-\cos B}{2},\frac{\sin A+\sin B}{2}\right)
$$
is $\sin^2((A+B)/2)\le (m(s)-m(t))^2$. Its integral over $l\le t\le s$ is $(Q_{\mathrm e}(s),-P_{\mathrm o}(s))$. Cauchy–Schwarz gives
$$
 Q_{\mathrm e}(s)^2+P_{\mathrm o}(s)^2\le (s-l)\int_l^s(m(s)-m(t))^2\,dt.
$$
[RotationTriangle.lean](../../SolitonClassification/RotationTriangle.lean) identifies the inner integral with the derivative of
$$
 (s-l)\int_l^s m^2-\left(\int_l^s m\right)^2.
$$
Bounding $s-l$ by $d/2$ on the first half and reflecting gives
$$
 \int Q_{\mathrm e}^2+\int P_{\mathrm o}^2\le d^2 M/4.
$$
The variance makes the estimate invariant under a constant change of angle.

## Torque and the odd equation

[RotationPitch.lean](../../SolitonClassification/RotationPitch.lean) uses $\int FQ=0$ and the shape equation to obtain
$$
 \int F_{\mathrm o}^2+b^2\int Q^2
 \le a^2\int P_{\mathrm o}^2-2ab\int P Q_{\mathrm e}.
$$
Cauchy–Schwarz, $\int P^2\le2.71^2\int Q^2$ and completion of a square yield the claimed force bound. If $M=0$ then both support differences vanish in squared norm. The same inequality gives $b=0$ because $\int Q^2>0$.

[RotationOddTest.lean](../../SolitonClassification/RotationOddTest.lean) differentiates the reflected curvature, writing $V=3k_{\mathrm e}^2/2+p^2/2$. Since $p$ vanishes at both ends, testing $p''+Vp=F_{\mathrm o}$ with $p$ gives
$$
 B=\int ((p')^2-Vp^2)=-\int p F_{\mathrm o}.
$$

## Two remaining estimates

The implication in the physical theorem takes exactly the following two additional bounds.
$$
 M\le (0.0839d)^2 K,\qquad
 K>0\ \Longrightarrow\ d^2B>45.5K .
$$
By $ad^4<400$, [RotationOddScale.lean](../../SolitonClassification/RotationOddScale.lean) converts the first into $d^4\int F_{\mathrm o}^2\le45.5^2 K$. If $K>0$ then Cauchy–Schwarz in the test identity gives $d^2B\le45.5K$, contradicting the second estimate. Hence $K=M=0$ and $b=0$.

Deriving these two spectral estimates from the curve still requires a Lean proof. The [written argument](AnalyticRotation.md) explains the angle and potential comparisons.

The [verification record](RotationOddVerification.json) covers the six reflection modules and also audits [CrossingRadians.lean](../../SolitonClassification/CrossingRadians.lean) for the [crossing angle](CrossingWindow.md).
