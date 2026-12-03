# Force on negative normal variations during strict growth records

Write \(E=\frac12\int k^2\,ds\), \(L=\int ds\), \(U=EL\), and \(F=k_{ss}+k^3/2\). The physical normal velocity is \(-F\). Fix the affine normal graph Hessian \(\mathcal H\) of the bending energy. On every smooth global flow, boundedness of this index at increasing records is equivalent to fourth-root growth of the length. The following calculation tests whether the flow must spend a definite amount of its velocity in the negative directions on such records. [Index criterion](../RectangularMorseIndex/MorseIndexAndLength.md)

**Theorem.** For each integer \(N\ge1\) and real \(p>0\), there is a smooth primitive, turning-zero free elastic flow whose entire future consists of strict increasing records of \(U\). In normalized graph coordinates over a fixed multiply traversed Bernoulli lemniscate, write \(\tau\) for similarity time, \(\widehat F=\rho^3 F\) for the physical force in the rescaled length units, and \(d\hat s\) for the actual rescaled arclength. There is a *fixed* space \(W\) of smooth scalar normal variations of dimension at least \(N\) such that on this trajectory
\[
 \widehat{\mathcal H}_\tau(w)\le-\eta\|w\|_{L^2(d\hat s)}^2\quad(w\in W),\qquad
 \|P_{W,\tau}\widehat F\|_{L^2(d\hat s)}
       =o\big((\partial_\tau U)^p\big)\quad(\tau\to\infty).
 \tag{1}
\]
Here \(P_{W,\tau}\) denotes orthogonal projection with the evolving arclength measure. The normalized total force has a strictly positive limiting norm. One may take the same \(\eta>0\) for all \(N,p\) in the reference scale below. After a late restart, every future record may be placed above any prescribed finite value by a choice of covering degree. On each of these individual primitive trajectories \(U\) tends to a finite limit and \(L(t)\asymp t^{1/4}\).

## Fourier modes on a repeated curve

For a smooth closed base curve of length \(l\), put \(J=\int kF\,ds\), \(K=\int k^2\,ds\). Assume \(J>0\). Let \(s\) be arclength on the \(d\)-fold traversal, and \(N_i(s)\) the coordinate components of its unit normal. For \(q=2\pi j/(dl)\) apply the localized translation identity to \(w=\cos(qs),\sin(qs)\). The sum of the four Hessians is exactly
\[
 d\big[-J+lq^4+\tfrac72 Kq^2\big].
 \tag{2}
\]
Indeed \(w_{\cos}^2+w_{\sin}^2=1\), and the corresponding derivative square sums are \(q^2\) and \(q^4\). The [Fourier translation identity](../../LengthGrowth/ActualFlow/FourierTranslationTrace.lean) proves the formula before specializing to a repeated curve. The density and the integrated trace are given in the [physical graph Hessian calculation](../../LengthGrowth/ActualFlow/TranslationLengthHessian.lean).

Choose \(0<\delta<\pi/l\) so that \(l\delta^4+(7/2)K\delta^2\le J/2\). For each \(1\le j\le\lfloor \delta dl/(2\pi)\rfloor\), one coordinate \(i=i(j)\) has cosine-sine pair with Hessian sum at most \(-dJ/4\). Its span is preserved by the shift \(s\mapsto s+l\), acting there by rotation through \(2\pi j/d\). The two fields are linearly independent since \(N_i\) is nonzero on an open interval. This rotation has angle strictly between zero and \(\pi\). Each invariant quadratic form on that plane is therefore scalar in the cosine-sine basis. This applies to both the Hessian and the arclength inner product. The sum of the squared norms of the pair is \(\int_0^{dl}N_i^2\,ds\le dl\), giving \(\mathcal H(w)\le-[J/(4l)]\|w\|_2^2\) on the entire plane.

Different selected planes are orthogonal in both forms: on their complexifications the characters \(e^{\pm 2\pi i j/d}\) are disjoint, and summing a nontrivial character over the cyclic group gives zero. Their real direct sum \(W\) therefore has the same strict bound, has zero average under the \(d\) shifts at each reference parameter, and satisfies
\[
    \dim W=2\left\lfloor\frac{\delta dl}{2\pi}\right\rfloor.
\]
The construction counts a positive fraction of all negative dimensions at a repeated expander: the preceding [upper bound](IndexUpperBound.md) is \(O(d)\) since the product scales as \(d^2\).

An exact \(d\)-fold traversal of any free flow stays \(d\)-fold at all times. Its scalar velocity is orthogonal to every nontrivial shift character, irrespective of the Hessian. This occurs during genuine *strict* records: the noncircular constrained figure-eight starts a free flow with \(U'(0)=0\) and \(U''(0)>0\). On a sufficiently short positive interval both \(J=L'\) and \(U'\) are positive. Equation (2) then gives linearly many negative dimensions in exactly unforced characters throughout an interval of strict records. The constants may be chosen uniformly on a compact subinterval using continuity of \(l,J,K\). [Initial acceleration](../SaturationGeometry/ElasticaRecordAcceleration.md)

## A primitive flow with arbitrarily little force in the same directions

Use the Bernoulli expander \(\beta\) in the reference scale where \(\rho=(a^4+30t)^{1/4}\), \(d\tau=\rho^{-4}dt\). One traversal has fixed normalized length \(l\) and \(J=(15/2)l>0\) at that scale. Choose \(d\ge3\) large enough for the preceding \(W\) to have dimension at least \(N\). All fields of \(W\) are now fixed functions of reference arclength on the \(d\)-periodic parameter circle; at a deformed graph they specify scalar variations in its current unit normal.

We give details of choosing the rate of symmetry breaking since that rate controls the exponent in (1). The single-traversal construction supplies an actual small normalized graph \(b(\tau)\), a real eigenvalue \(\lambda<0\), and \(A_0>0\) with
\[
 U_\beta-U_b(\tau)\sim A_0e^{\lambda\tau},\qquad
 \partial_\tau U_b(\tau)\sim-\lambda A_0e^{\lambda\tau}.
\]
Its \(H^6\) norm is \(O(\varepsilon e^{\lambda\tau})\), and \(e^{a_0\tau}b\in L^2(H^8)\) with norm \(O(\varepsilon)\) for every fixed \(0<a_0<-\lambda\). These estimates follow from its eigenmode plus weighted-remainder construction. Repeat this exact solution \(d\) times, retaining the name \(b\). Its product and its derivative acquire the factor \(d^2\). [Single-period graph, eigenmode and weighted inverse](../SaturationGeometry/IncreasingLemniscateRecords.md)

Write the graph equation \(f'=Af+Q(f)\), with \(DQ(0)=0\). In the sector of functions acquiring \(e^{2\pi i/d}\) under a single shift, there are real eigenvalues \(\nu\to-\infty\). For fixed \(d\) this follows from the simple high-frequency eigenvalues of the principal fourth derivative, a spacing of order \(j^3\), the lower-order resolvent bound \(O_d(j^{-1})\), and reflection followed by complex conjugation in this same sector. Take \(\nu<\min(\lambda,p\lambda)\). Let \(h\) be the real part of a phased corresponding eigenfunction, with different values on all \(d\) sheets at a point of an embedded reference arc. The ordinary differential eigenvalue equation gives a nonzero value on such an arc; finitely many forbidden phases give the sheet separation. [Shift-sector eigenvalues and distinct heights](../SaturationGeometry/PrimitiveLargeRecords.md)

Fix \(0<a_0<-\lambda\). Choose \(-\nu<\mu<\min(-\nu+a_0,-2\nu)\) with no spectrum on \(\operatorname{Re}z=-\mu\). Seek a solution \(f=b+y+r\), \(y=h_0e^{\nu\tau}h\), using the weighted right inverse for \(\partial_\tau-A\) on the entire \(d\)-periodic circle. Its source norm is \(Y_\mu=\|e^{\mu\tau}\cdot\|_{L^2(H^4)}\); its solution norm \(X_\mu\) controls weighted \(H^1(H^4)\cap L^2(H^8)\) and the weighted \(H^6\) trace uniformly in time.

The equation for \(r\) has right side \(Q(b+y+r)-Q(b)\). At \(r=0\), the tame difference bound for \(Q\) estimates its \(Y_\mu\)-norm by \(C_d(|\varepsilon h_0|+h_0^2)\). Indeed, products with \(b\) use either its pointwise \(H^6\) decay or its weighted \(L^2(H^8)\) bound together with \(\mu+\nu<a_0\). Pure products of \(y\) use \(\mu+2\nu<0\). For a difference in \(r\), the same tame bound puts the low spatial factor in uniform \(H^6\) and the high one in \(L^2(H^8)\), with the weight on the difference. Its Lipschitz constant on an \(X_\mu\) ball of radius \(R\) is at most \(C_d(|\varepsilon|+|h_0|+R)\). The bounded right inverse and contraction on a ball of radius \(O_d(|\varepsilon h_0|+h_0^2)\) give \(r=O_{H^6}(e^{-\mu\tau})\) for sufficiently small nonzero parameters. The graph equation also gives \(r'=O_{H^2}(e^{-\mu\tau})\), by the pointwise quadratic difference estimate in \(H^2\), the bounds on \(b,y,r\), and \(\mu+\nu<-\lambda\). Positive-time parabolic smoothing and the normal-gauge change give an actual smooth closed physical flow. This argument uses the exact invariant solution \(b\) as background; its nonlinear terms cancel from the source.

The sheet separation of \(y\) dominates \(r\) since \(\mu>-\nu\), and \(b\) has identical heights on each sheet. The embedded reference arc and its separated compact complement give a point visited once for every sufficiently late \(\tau\), proving primitivity. Turning number is zero by regular homotopy to the reference. The difference \(f-b=O_{H^6}(e^{\nu\tau})\) and its time derivative in \(H^2\) have faster decay than \(e^{\lambda\tau}\). The smoothness of \(U\) on graphs gives \(\partial_\tau U_f\sim-d^2\lambda A_0 e^{\lambda\tau}>0\), with \(U_f\to d^2U_\beta\). Restart sufficiently late.

The quadratic forms and their \(L^2\) norms on fixed \(W\) converge to those at the reference by \(H^6\) convergence. Thus the first bound of (1) holds with \(\eta=J/(8l)\) after a further restart. For the projection bound put \(m_f=d\hat s_f/ds\), \(m_b=d\hat s_b/ds\). In reference arclength the force times the density is a smooth map of the graph and its first four derivatives on this regular neighborhood, giving
\[
 \|\widehat F_fm_f-\widehat F_bm_b\|_{L^2(ds)}=O_d(e^{\nu\tau}).
\]
The product for \(b\) is invariant under all sheet shifts and has zero pairing with \(W\). Since \(m_f\to1\) uniformly, taking the supremum of pairings over unit vectors of \(W\) in the actual measure yields \(\|P_{W,\tau}\widehat F_f\|=O_d(e^{\nu\tau})\). The choice \(\nu<p\lambda\) proves (1). Convergence to the Bernoulli curve gives \(\|\widehat F_f\|_{L^2(d\hat s)}\to\sqrt{d\int_\beta F_\beta^2\,ds}>0\). In fact the same projection estimate holds for the entire orthogonal complement of the invariant functions in the *reference* measure if the projected quantity is the density-weighted force.

## What remains for the length question

The modes above are negative on an infinite interval of a single primitive trajectory with nonzero record growth. A law requiring the actual velocity to excite every such family by any fixed power of the growth rate fails even on that interval. All examples have a finite index bound depending on the initial curve. An estimate for the *creation* of new directions on a single trajectory would have to charge the appearance of further negative dimensions or constrain modes that occur at successive spatial scales. The full index can rise during an interval of decreasing product on a primitive flow. The general bound remains undecided. [Actual index increase near circles](IndexCreationNearCircles.md) · [Miura and Wheeler, §1.2](https://arxiv.org/html/2404.12619v3#S1.SS2)
