# Integrability of the maximum material speed

Let \(\gamma(t,u)\) be a smooth closed immersed global normal free elastic flow. Write \(s\) for arclength, \(L\) for the length of a slice, and \(F=k_{ss}+\tfrac12 k^3\) for its signed normal force. At every positive time the normal velocity has magnitude \(|F(t,u)|\). Define \(m(t)=\max_{0\le u\le P}|F(t,u)|\), where \(P\) is the material period. Then
\[
\int_0^\infty m(t)^{12/7}\,dt<\infty .
\]
There exists a smooth real function \(V\) such that \(|F(t,u)|\le m(t)\le V(t)\) for every \(t\ge0\) and every material label \(u\), and \(V\in L^{12/7}((0,\infty),dt)\). The time function \(V\) can be chosen constant near the initial time. Both bounds apply to the same material parametrization throughout the evolution.

## Spatial estimate

Fix one slice and put
\[
D=\int F^2\,ds,\qquad J=\int F_s^2\,ds,\qquad
Y=\int F_{ss}^2\,ds,\qquad K=\int|F F_s|\,ds.
\]
The minimum of \(F^2\) is at most \(D/L\). Integrating \((F^2)_s=2FF_s\) from a minimum to any point gives \(F^2\le D/L+2K\). Cauchy–Schwarz gives \(K^2\le DJ\). Periodic integration by parts gives \(J=-\int F F_{ss}\,ds\), hence \(J^2\le DY\) and \(K^4\le D^3Y\).

The closed-curve inequality \(1\le DL^5\) bounds \(D/L\) by \(D^{6/5}\). Write \(W=D^{-2/3}Y\) and \(B=D+W\). Since \(D>0\), \(D^3Y=D^{11/3}W\le B^{14/3}\). Thus \(K\le B^{7/6}\) and
\[
|F|^2\le (D^{1/30}+2)B^{7/6}
       \le \big[(2+D^{1/60})B^{7/12}\big]^2 .
\]
The quantities on the right depend only on the time slice. The formal proof changes each slice to arclength, proves the estimates over one period, and uses periodicity to cover arbitrary material labels. [Spatial interpolation](../../LengthGrowth/ActualFlow/MaterialForceInterpolation.lean) · [Pointwise estimate](../../LengthGrowth/ActualFlow/MaterialForceSpeedBudget.lean)

## Time estimate

Define \(H=(2+D^{1/60})B^{7/12}\). On a tail \((a,\infty)\) with \(a>0\), the force evolution and the energy identity give \(D\le M_a\), \(\int_a^\infty D\,dt<\infty\), and \(\int_a^\infty W\,dt<\infty\). It follows that
\[
H^{12/7}\le (2+M_a^{1/60})^{12/7}\, B.
\]
The functions \(D,Y\) are smooth for positive times. In fixed material coordinates they are integrals over a compact period of jointly smooth functions. Differentiating under the integral inductively gives all time derivatives. The strict positivity of \(D\) and \(B\) makes \(H\) smooth there. [Force evolution and tail integrals](../../LengthGrowth/ActualFlow/AngularSpeedTail.lean) · [Smoothness of the masses](../../LengthGrowth/ActualFlow/SmoothForceMass.lean) · [Tail power estimate](../../LengthGrowth/ActualFlow/MaterialForceSpeedTail.lean)

The actual force is jointly continuous on \([0,2]\times[0,P]\). Choose \(M\) bounding \(|F|\) there and a smooth function \(q\) taking values in \([0,1]\), equal to zero on \(t\le1\) and one on \(t\ge2\). Set \(V=(1-q)M+qH\). Each active term in this convex combination bounds the absolute force at forward times. The formula gives a smooth function on the whole real line and its \(12/7\) power is integrable on \((0,\infty)\). Compactness of a period gives continuity of \(m\) on the closed forward time axis. Domination by \(V\) yields the claimed \(L^{12/7}\) estimate for \(m\). [Global smooth majorant](../../LengthGrowth/ActualFlow/GlobalMaterialForceSpeed.lean) · [Actual maximum](../../LengthGrowth/ActualFlow/MaterialForceMaximum.lean)

The resulting time estimate controls the magnitude of material motion. A directional migration statement also requires geometric information about that motion.
