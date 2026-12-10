# Direction and sign of bending on small-force slices

Let a smooth closed immersed plane curve have length \(L\), unit tangent \(T\), signed curvature \(k\), bending energy \(E=\frac12\int k^2\,ds\), and force \(F=k_{ss}+k^3/2\). Put \(D=\int F^2\,ds\) and
\[
 \delta=\frac{D L^2}{8E^3},\qquad \nu=\frac{k^2}{2E}\,ds .
\]
The following estimates hold for every such curve, with a universal constant \(C\), independently of its period, turning number, and self-intersections:
\[
 \left|\int {\rm sgn}(k)\,d\nu\right|\le C\delta^{1/3},\qquad
 \left|\int (v\cdot T)^2\,d\nu
       -\int \frac{2+(v\cdot e)^2}{5}\,d\nu\right|
       \le C\delta^{1/3}\quad (|v|=1).                              \tag{1}
\]
Here \(e\) is the unit direction of the elastic stress \(\mathbf S=(k^2/2)T+k_sN\). Its value where \(\mathbf S=0\) can be assigned arbitrarily, since \(k=0\) there. In particular small force in these normalized units requires nearly equal positive and negative bending energies. Every direction carries between \(2/5-C\delta^{1/3}\) and \(3/5+C\delta^{1/3}\) of the bending-weighted squared tangent projection.

## A spatial averaging identity

Dilate space by \(m=(2E/L)^{1/2}\). In these units the period is \(P=mL\), \(\langle k^2\rangle=1\), and \(\langle F^2\rangle=\delta\), where brackets denote the arclength average over the full period. Write \(S=|\mathbf S|\). Away from \(S=0\) form
\[
 z=\frac{k}{\sqrt{2S}},\quad w=\frac{k_s}{S},\qquad z^4+w^2=1,\qquad
 T=z^2 e-wJe .
\]
Here \(J\) rotates through \(+\pi/2\). The Frenet equations give \(\mathbf S_s=FN,\ S_s=wF\), and
\[
 (z,w)_s=\sqrt S\,V(z,w)+\frac{F}{S}(-zw/2,1-w^2),\quad
 V=(w/\sqrt2,-\sqrt2 z^3),\qquad e_s=(F/S)(N-we).
\]
The smooth compact curve \(M=\{z^4+w^2=1\}\) has no critical point of \(V\), so there is one periodic orbit. Let \(\pi\) be its normalized time measure. For a \(C^1\) test \(\psi(z,w,e)\) of zero \(\pi\)-mean at every \(e\), there is a periodic \(C^1\) solution of \(V G=\psi\). Indeed in the time parametrization of this orbit integrate \(\psi\) from a fixed phase. The zero-mean identity makes the primitive periodic, and differentiating the finite-interval integral gives the \(e\) derivatives. All the relevant norms of \(G\) are bounded on the compact parameter space. Derivatives with respect to phase may equivalently be taken after a \(C^1\) extension to a neighborhood of \(M\).

Choose a smooth \(\chi\) equal to zero on \((-\infty,1]\), equal to one on \([2,\infty)\), taking values in \([0,1]\), and with bounded derivative. Differentiate \(\sqrt S\,\chi(S/H^2)G\), for \(H>0\), along the closed curve. The derivative equals \(S\chi\psi\) plus terms bounded by \(C_\psi |F|/H\). For the cutoff term use \(H^2\le S\le2H^2\) on the derivative's support. The primitive vanishes on an open neighborhood of the zeros of \(S\), so no matching boundary terms occur there. Periodicity gives
\[
 \left|\left\langle S\chi(S/H^2)\psi\right\rangle\right|
 \le C_\psi \frac{\sqrt\delta}{H}.                                  \tag{2}
\]
The same proof holds on a high-stress band with a fixed smooth rescaled cutoff. Removing the low-stress part costs at most \(2H^2\|\psi\|_\infty\). Choosing \(H=\delta^{1/6}\) proves \(|\langle S\psi\rangle|\le C_\psi\delta^{1/3}\). The case \(\delta=0\) follows by taking \(H\downarrow0\).

The time measure \(\pi\) is invariant under \(z\mapsto-z,\ w\mapsto w\) and under \(w\mapsto-w,\ z\mapsto z\), by time reversal and uniqueness. The first part of (1) follows by taking \(\psi=2z|z|\). To verify the second part, average \(V(z^3w)=(3z^2-5z^6)/\sqrt2\) around the orbit. Thus \(\pi(z^6)=3\pi(z^2)/5\) and \(\pi(z^2w^2)=2\pi(z^2)/5\). The mixed term \(\pi(z^4w)\) vanishes. Consequently the test \(2z^2[(v\cdot(z^2e-wJe))^2-(2+(v\cdot e)^2)/5]\) has zero mean at each \(e\). Multiplication by \(S\) and the normalization \(\langle k^2\rangle=1\) give the claimed estimate. The constants are uniform in \(v\) by rotation invariance.

More generally, for a bounded \(C^1\) phase observable \(f\) define its bending-weighted orbital mean at stress direction \(e\) by \(\bar f(e)=\pi(z^2 f)/\pi(z^2)\). Equation (2) applies to \(\psi=2z^2(f-\bar f)\). The limiting relative tangent angle \(\phi=\arg(T/e)\) has bending-weighted density proportional to \(\sqrt{\cos\phi}\) on \([-\pi/2,\pi/2]\). Both signs of curvature contribute with equal weight at every relative angle. Indeed \(z^2=\cos\phi\); for fixed positive stress the unforced orbit has \(\phi_s=k=\pm\sqrt{2S\cos\phi}\) on its two sign branches, which traverse the same range in opposite directions. The same conclusion for continuous phase tests follows by uniform approximation and the unit mass of \(\nu\).

## Consequences along a single flow

For an actual global normal free elastic flow \(E'=-D\) and \((L')^2\le2ED\). Suppose \(E_\infty>0\). The secant estimate \(L(t)\le L(0)+E(0)\sqrt t\) implies \(\int_1^\infty dt/L(t)^2=\infty\). On the other hand
\[
 \int_1^\infty \delta(t)\,\frac{dt}{L(t)^2}
      =\int_1^\infty \frac{D(t)}{8E(t)^3}\,dt<\infty .
\]
Thus for each positive threshold the times above it have finite \(dt/L^2\) measure. The same holds for each fixed positive error in either estimate in (1); in the second estimate one may take the supremum over all directions. In particular there is a sequence of times on the same trajectory along which the full bending distribution has the stated sign and directional laws. This conclusion does not assume that all bending lies at high stress. For sequences with merely bounded \(\delta\), (2) instead controls the high-stress bending component with an absolute \(O_\psi(H^{-1})\) error.

The slices can in fact be taken to be strict growth records for \(U=EL\). Write \(\mathcal A(t)\) for the larger of the two absolute defects in (1), with a supremum over unit directions in the second. At every time, Cauchy–Schwarz and the definition of \(\delta\) give
\[
 \mathcal A^{3/2}(\log U)'_+
 \ \le C^{3/2}\sqrt\delta\,(\log L)'_+
 \ \le \tfrac12 C^{3/2} D/E .
\]
The same inequality on the right holds with \(\sqrt\delta\,(\log U)'_+\) and constant \(1/2\). On each compact interval the running maximum \(Q(t)=\max_{1\le s\le t}\log U(s)\) is Lipschitz. Where \(Q'>0\) and the derivative exists, \(\log U=Q\) and \((\log U)'=Q'>0\): off the contact set the running maximum is locally constant, and at a contact differentiability makes the derivative of \(Q-\log U\) zero. Therefore \(\int\sqrt\delta\,dQ\le\frac12\log(E(1)/E_\infty)<\infty\) on a positive plateau. The known divergence of \(L\) gives \(Q\to\infty\). There are escaping times with \(Q'>0\) and \(\delta\to0\). The earlier concentration theorem applies at all these global records: the bending measures, after mapping the position to \((X-O)/L\), converge to the point mass at zero, while their global tangent and sign distributions obey (1). The latter statement concerns the bending directions at the collapsing spatial scale. [Bending mass at records](../RecordSweptArea/BendingMassAtRecords.md)

There is also an implication when either defect in (1) stays bounded below by a positive constant at all sufficiently late times. Then \(\delta(t)\ge c>0\) there and \(E(t)\to0\). In fact \(D\ge8c E^3/L^2\) and \(L'/L\le D/(2\sqrt c\,E)\). Integration gives \(L\le C E^{-s}\) for \(s=1/(2\sqrt c)\), hence \(D\ge c' E^{3+2s}\) and \(E=O(t^{-1/(2+2s)})\). The physical time-secant bound \(|L(2t)-L(t)|\le E(t)\sqrt t\) and the same bound for a last partial dyadic interval then yield \(L=O(t^{s/(2+2s)})\). This excludes a positive energy plateau under persistent excess directional concentration or persistent signed bending imbalance.

The phase identity allows arbitrary mixtures of stress directions, and long nearly rectangular wave trains have exactly this limiting distribution. Neither (1) nor (2) bounds the number of such waves produced by a single long-time trajectory. The unrestricted fourth-root growth question remains open.

## The distributional normal force at a hypothetical positive plateau

Along the strict growth records selected above let \(Y=(X-O)/L\) for fixed physical \(O\). After passing to a subsequence the symmetric matrices \(\int e\otimes e\,d\nu\) converge to a positive semidefinite matrix \(M\) of trace one. For **every** smooth compactly supported ambient vector field \(v:\mathbb R^2\to\mathbb R^2\) one then has
\[
             \frac{L}{E}\oint F\,N\cdot v(Y)\,ds
                   \longrightarrow -M:Dv(0).                         \tag{3}
\]
Thus the pushed-forward vector distributions converge to \({\rm div}(M\delta_0)\). The limiting functional is nonzero and has order one. This identifies the weak force after spatial collapse, including its matrix coefficient.

Indeed vary this actual closed curve by the ambient displacement \(L v(Y)\). The standard first variation equals \(\int F N\cdot L v(Y)\,ds\). To compute the variation directly, use the integrand \(\frac12[X',X'']^2/|X'|^5\) with the original arclength parameter. The first-order change in the oriented cross product is \(k\,{\rm tr}(Dv)+N\cdot D^2v[T,T]/L\), since \([T,N]=1\). The derivative of the speed factor is \(-5T\cdot Dv\,T\). Dividing by \(E\) gives
\[
 \int [2\,{\rm tr}(Dv(Y))-5 T\cdot Dv(Y)\,T]\,d\nu
        +\frac1{EL}\int k\,N\cdot D^2v(Y)[T,T]\,ds.                  \tag{4}
\]
The second term is at most \(\sqrt{2/(EL)}\|D^2v\|_\infty\) in absolute value. On the selected records \(EL\to\infty\) and the pushforward of \(\nu\) by \(Y\) tends to \(\delta_0\). Hence replacing \(Dv(Y)\) by \(Dv(0)\) costs \(o(1)\). Polarization of (1), or diagonalization of the symmetric part of \(Dv(0)\), now converts the remaining expression to \(-M:Dv(0)+o(1)\). The subsequence is fixed by the matrix coefficient and works for all tests. Choosing \(v(y)=y\) near zero exhibits the nonzero trace. A directional derivative of a point mass with nonzero coefficient cannot be a finite vector measure; for instance use \(v_\epsilon(y)=\epsilon v(y/\epsilon)\) and let \(\epsilon\downarrow0\).

The concentration theorem and normal equation enter only here and in the record selection above. Equations (1)–(2) apply already to a single closed slice. The full signed phase law, record selection, and distributional force conclusion are established in this manuscript. The Lean modules separately verify polynomial phase primitives, their force errors, and the integrated regularized relative-direction estimate on closed Frenet curves.
