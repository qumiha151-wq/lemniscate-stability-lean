# Fourth-root length growth when the initial bending is at most 112

Let \(U=L\int k^2\,ds\) for a smooth immersed closed plane curve. If \(U(0)\le112\), then \(U(t)\le112\) and \(L(t)\le C(1+t)^{1/4}\) for all \(t\ge0\) along the free elastic flow. The constant can depend on the flow. These estimates allow arbitrary initial turning and symmetry. [Length theorem](../../LengthGrowth/ActualFlow/CalibratedLength.lean)

To see why the initial energy controls the winding, lift the tangent angle of a zero-turn curve to a periodic real function. Write \(a\) for half the difference between its maximum and minimum. The closed curve has zero mean tangent, which implies \(a>\pi/2\). If \(a\ge\pi\), Cauchy–Schwarz gives \(U\ge16\pi^2\). Otherwise the angle crosses its full range in both directions. Applying Cauchy–Schwarz with weight \(\sqrt{\cos u-\cos a}\) gives

\[
 U(-\cos a)\ \ge\ 16\left(\int_0^a\sqrt{\cos u-\cos a}\,du\right)^2 .
\]

The substitution \(\sin(u/2)=\sin(a/2)\sin x\) expresses the right side as an integral over a fixed interval. A ninth-degree rational polynomial bounds the inverse square root in that integral from below. Integrating its ten terms and using a rational tangent line shows that the displayed bound implies \(U>112\). [Crossing estimate](../../LengthGrowth/ActualFlow/ZeroTurnCalibration.lean) · [Change of variables](../../LengthGrowth/ActualFlow/HalfAngleSubstitution.lean) · [Integral estimate](../../LengthGrowth/ActualFlow/ZeroTurnEllipticIntegral.lean)

Thus an initial curve satisfying the hypothesis has nonzero turning number. Cauchy–Schwarz excludes absolute turning numbers at least two. Its turning number is consequently \(+1\) or \(-1\), and its initial energy satisfies the higher once-turning ceiling \((57069/5000)\pi^2\). Conservation of turning and the previously proved product barrier now give the length bound. The general length-growth question remains open. [Initial turning](../../LengthGrowth/ActualFlow/CalibratedTurning.lean) · [Once-turning barrier](../NashLengthBarrier/NashLengthBarrier.md)

There is a further consequence using the published sharp energy bound for self-intersections. Write \(B_8=4\varpi^*\approx112.43961\). If \(U(0)<B_8\), the initial curve is embedded. The turning theorem for embedded plane curves gives signed turning number \(+1\) or \(-1\). Since \(B_8<(57069/5000)\pi^2\), the once-turning result proves the fourth-root length bound for this larger open range. This extension uses the published geometric theorem. The independent Lean proof in this length project covers every initial curve with \(U(0)\le112\). [Sharp multiplicity inequality, Theorem 1.1](https://link.springer.com/article/10.1007/s00526-023-02559-7)
