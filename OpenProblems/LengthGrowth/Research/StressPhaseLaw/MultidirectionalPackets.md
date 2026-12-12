# Closed growing packets with any limiting stress tensor

Fix an integer turning number \(w\) and a positive semidefinite symmetric \(2\times2\) matrix \(M\) of trace one. There exist smooth closed immersed initial curves of turning number \(w\), normalized to have bending energy one, and positive times on their respective free elastic flows at which all the following properties hold as the sequence index tends to infinity.

* \(U=EL\) is strictly increasing from time zero up to the time in question, \(E\to1\), and \(U\to\infty\).
* With \(F=k_{ss}+k^3/2\), \(D=\int F^2\,ds\), and \(\delta=DL^2/(8E^3)\), one has \(\delta\to0\).
* The supremum of \(|X|/L\) on the entire curve tends to zero.
* For \(d\nu=k^2 ds/(2E)\) and \(e=((k^2/2)T+k_sN)/|(k^2/2)T+k_sN|\), the bending-weighted tensor \(\int e\otimes e\,d\nu\) tends to \(M\). Values at zero stress are immaterial. In particular both eigenvalues may be strictly positive.

For the positive-time assertion the curves may further be chosen to have an image point with exactly one preimage. For turning number zero, allowing multiple covers, the record times may be any prescribed sequence of positive physical times, for instance \(t_j=j\). Each member of the sequence evolves from its own initial immersion. The ratio of the observation time to the fourth power of initial length need not be large.

## Periodic arcs and smooth joins

Let \(0<\lambda<1/8\). Solve the ordinary differential equation
\[
      k''+\tfrac12 k^3=\lambda k,\qquad (k(0),k'(0))=(1,0).
\]
The first integral is \((k')^2=(1-k^2)((1+k^2)/4-\lambda)\). The orbit oscillates smoothly between \(1\) and \(-1\). Its period \(p_\lambda\), its reciprocal and the derivatives of \(k\) in arclength of each fixed finite order are bounded uniformly as \(\lambda\downarrow0\). For the period this follows from the quadrature on \(0\le k\le1\) after setting \(k=\sin u\). The same quadrature shows that \(\int_0^{p_\lambda}k^2 ds\) stays bounded above and away from zero. The sign symmetry gives \(k(s+p_\lambda/2)=-k(s)\). Consequently the angle \(\theta(s)=\int_0^s k\) and the tangent \(T=(\cos\theta,\sin\theta)\) are periodic. Throughout a train of full periods the vector
\[
       (k^2/2-\lambda)T+k'N=(1/2-\lambda)(1,0)
\]
is constant by the Frenet equations. Thus the elastic stress has size at least \(1/2-2\lambda\), and its direction tends uniformly to \((1,0)\) as \(\lambda\downarrow0\).

For an integer \(n\ge0\) form a block with a train of \(n\) periods surrounded by two unit collars. On the first collar \([-1,0]\) use the angle \(\eta(s+1)\theta(s)\), where \(\eta\) is a fixed smooth step equal to zero near \(0\) and one near \(1\). On the last collar, with \(s=np_\lambda+r\) and \(0\le r\le1\), use \((1-\eta(r))\theta(r)\). Finish the block with one more unit interval of angle \(\pi\eta(r)/2\). The unit tangent defined by this angle has a smooth straight beginning and ending. Its final angle is \(\pi/2\) greater than its starting angle. All non-train pieces have uniformly bounded length, curvature and its first two derivatives. Integrating the tangent gives a smooth arclength immersion for every \(n\), including \(n=0\).

Write the eigenvalues of \(M\) as \(\alpha,1-\alpha\), initially taking the eigenvectors as coordinate axes. Choose \(n_1=\lfloor\alpha N\rfloor,\ n_2=N-n_1\) and \(\lambda=N^{-1/4}\), taking \(N\) sufficiently large. Concatenate four blocks with the respective numbers of periods \(n_1,n_2,n_1,n_2\), rotated by \(0,\pi/2,\pi,3\pi/2\). Opposite blocks are exact rotations by \(\pi\) of the same parametrized block. Their displacements cancel in pairs, so the component closes exactly. The total turning is \(2\pi\). Append its reflection across the first coordinate axis, translated to start at the same base point \(0\). The straight collars make this concatenation smooth to all orders. This closed cell has turning number zero and length \(P_N\asymp N\); its diameter is at most \(P_N\). Each cell contains \(4N\) wave periods and a uniformly bounded total collar and corner length.

Traverse the closed cell \(q\) times. To realize a prescribed fixed \(w\ne0\), append \(|w|\) fixed loops of signed turning \({\rm sgn}(w)\). Such a loop can be made explicitly by concatenating four rotated copies of a unit tangent block \((\cos(\pi\eta(r)/2),\sin(\pi\eta(r)/2))\) and reflecting for negative sign. These pieces have smooth straight collars and close by the same displacement cancellation. Rotate the entire curve to the specified eigenbasis, reversing one eigenvector if needed to make this rotation orientation preserving. The whole curve stays in a ball of radius \(C_w+P_N\) centered at zero, and has length \(qP_N+O_w(1)\).

## Product growth and tensor limit

Write \(b=\langle k^2\rangle,\ c=\langle kF\rangle,\ d=\langle F^2\rangle\), where brackets denote full arclength averages. Uniformly in \(q\ge1\), as \(N\to\infty\),
\[
  0<b_0\le b\le b_1,\qquad |c-\lambda b|\le C_w/N,\qquad
  |d-\lambda^2 b|\le C_w/N .
\]
These follow by removing the collars, corners and appended fixed loops from the integrals. On every remaining interval \(F=\lambda k\) exactly. Each removed piece has bounded length and bounded \(k,F\), and their total relative length is \(O_w(N^{-1})\). In particular \(\delta=d/b^3\to0\). For the unconstrained free elastic flow the instantaneous rate is
\[
             U'/L^2=bc/2-d
                       =\lambda b^2/2-\lambda^2 b+O_w(N^{-1})>0 .
\]
On the wave trains the tensor \(e\otimes e\) is within \(O(\lambda)\) of the projection onto the corresponding axis. The discarded pieces carry \(O_w(N^{-1})\) of the bending. Each full wave contributes exactly the same bending weight, so the two axis weights tend to \(\alpha,1-\alpha\). These estimates give the specified matrix, including degenerate endpoints.

Take \(N,q\to\infty\). The full unscaled energy is comparable to \(qN\). Dilate the full curve by this energy, so its new energy is exactly one. The scale-invariant \(U,\delta,\sup |X|/L\), and the bending tensor retain their values. In particular \(U\asymp(qN)^2\) and \(\sup |X|/L=O_w(1/q)\). The sign of \(U'\) is preserved. Smooth existence for the free elastic flow gives a positive time window on which the derivative remains strictly positive. For each individual curve choose a positive observation time so close to zero that the relative change in \(U\) and the absolute changes in \(E,\delta,\sup|X|/L\) and the tensor are at most \(1/N\). For tensor continuity observe that \(k^2 e\otimes e\) extends continuously through the zeros of stress with value zero. These times are strict growth records from the initial time. The proof also shows that at these records the bending law and the distributional dipole of [the phase and force estimates](StressPhaseLaw.md) have the prescribed matrix coefficient \(M\).

The positive-time construction can also be made primitive for each \(w\). Choose a unit vector \(v\), a material label \(s_0\) maximizing \(v\cdot X(s)\), and a smooth bump \(\chi\) whose strict unique maximum is \(1\) at \(s_0\) with \(\chi''(s_0)<0\). Replace \(X(s)\) by \(X(s)+\epsilon\chi(s)v\). Its maximum projection in direction \(v\) is unique and nondegenerate, so its maximizing image point has exactly one preimage. For each individual immersion this deformation can be taken arbitrarily small in the smooth topology. It preserves immersion, turning number, and strict positivity of product growth. Choose its size so that all errors above tend to zero, then restore energy one by dilation. On a sufficiently short interval the strict unique nondegenerate projection maximum persists by compactness and \(C^2\) continuity. Thus the selected positive-time curves also have a point with a single preimage.

For the prescribed times with \(w=0\), use the unperturbed cell. Consider its unscaled flow before choosing \(q\). Continuity gives a window \([0,\tau_N]\) with \(U'>0\), relative energy and product errors at most \(1/N\), and changes in \(\delta\) and the bending tensor at most \(1/N\). Shrink it so that single-cell length remains at least \(P_N/2\) and the entire single cell stays inside the ball of radius \(2P_N\). The \(q\)-fold traversal of this time-dependent solution is a free elastic flow. Dilating it by \(a=q E_{\rm cell}(0)\) transforms a time \(s\) to \(a^4s\). Given any prescribed \(t_N>0\), choose \(q\ge N\) large enough that \(t_N/a^4\le\tau_N\). Its energy at \(t_N\) is \(E_{\rm cell}(t_N/a^4)/E_{\rm cell}(0)\); the relative diameter is at most \(4/q\). The other assertions follow from invariance under covering and dilation of \(\delta\), the bending tensor and the sign of product growth. These flows start with different, increasingly long normalized curves. Whether one fixed smooth initial curve can exhibit the same behavior along an escaping sequence remains unresolved.

## Verification

The Lean theorems **packet_first_integral** and **packet_stress_constant** establish the conserved oscillator energy and projected stress. **packet_record_growth** proves positivity of the growth expression with explicit tolerances for the two connector errors. **energy_one_cover** verifies the cover and dilation identities for energy, relative diameter, normalized force and product growth. The existence of the periodic oscillator, geometric gluing and selection of observation times are proved in this manuscript.
