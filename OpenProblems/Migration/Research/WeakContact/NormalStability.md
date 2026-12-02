# A periodic energy identity for normal variations of the free elastic flow

Take a smooth family of immersed closed solutions of \(X_t=-F N\), with \(F=k_{ss}+k^3/2\), \(T_s=kN\), and arclength derivative \(\partial_s\). At one member of the family decompose the variation at fixed material label as \(Z N+W T\). The scalar normal variation satisfies
\[
 Z_t=-\{Z_{ssss}+\tfrac52k^2 Z_{ss}+5kk_s Z_s+
 (3k_s^2+4kk_{ss}+\tfrac32 k^4)Z\}.
\]
Indeed a normal variation has \(\delta k=Z_{ss}+k^2 Z\) and \([\delta,\partial_s]=kZ\partial_s\). Applying these formulas to \(F\) gives the displayed spatial operator. A tangential variation adds \(WF_s\) to the force derivative. In differentiating \(Z=\partial_\epsilon X\cdot N\) in time this contribution cancels the term from \(N_t=F_s T\). The measure evolves by \(\partial_t ds=kF\,ds\).

Write \(J=\frac12\int Z^2\,ds\). For every real number \(a\), integration over the parameter circle gives
\[
 J'=-\int(Z_{ss}+ak^2Z)^2\,ds-(2a-\tfrac52)\int k^2 Z_s^2\,ds
       +\int V_a Z^2\,ds,
\quad
 V_a=(2a-3)k_s^2+(2a-\tfrac72)kF+(a^2-a+\tfrac12)k^4 .
\]
The difference of the original variation density and the right-hand density is the arclength derivative of
\[
 Z_s Z_{ss}-ZZ_{sss}+(2a-\tfrac52)k^2ZZ_s-2akk_s Z^2 .
\]
Its integral vanishes by periodicity. In particular \(V_{7/4}=\frac{29}{16}k^4+\frac12k_s^2\), \(V_{5/4}=\frac{13}{16}k^4-\frac12 k_s^2-kF\), and \(V_{3/2}=\frac54 k^4-\frac12 kF\). For \(a\ge5/4\) the two terms preceding \(V_a\) are nonpositive. Thus \(\|Z(t)\|_2\le\exp(\int_{t_0}^t \max_s V_a\,dt)\|Z(t_0)\|_2\), with the arclength measure at the respective times. The identity is spatial at each time, so a bounded measurable choice of \(a(t)\ge5/4\) also gives the estimate. It bounds propagation of a normal perturbation along an actual trajectory.

Lean checks the periodic integral identity for every \(a\), the one-sided bound for \(a\ge5/4\), and the special potential at \(7/4\). The variation in the family parameter, its geometric time evolution and the Gronwall argument are written deductions. [NormalJacobiEnergy.lean](../../Migration/NormalJacobiEnergy.lean)

