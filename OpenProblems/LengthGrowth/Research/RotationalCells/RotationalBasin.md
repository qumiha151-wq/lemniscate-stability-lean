# A rotationally symmetric basin for the expanding circle

Consider the smooth closed planar free elastic flow in the normalization
\(X_t=-(k_{ss}+k^3/2)\nu\), with \(E=\frac12\int k^2\,ds\). Write \(m\ne0\) for the signed turning number. Suppose the initial arclength curvature has period \(L(0)/N\) for some positive integer \(N\). The period need not be minimal.

**Theorem.** Put \(\mu=2\pi m/N\), \(B(t)=2E(t)L(t)/N^2\). Suppose \(|\mu|<\sqrt{3/2}\) and
\[
\sqrt{B(0)}<p_+,\qquad
p_\pm=\sqrt6\pm\sqrt{\,6-\sqrt{24}|\mu|\,}.
\]
Then \(L(t)=O((1+t)^{1/4})\), \(B(t)\to\mu^2\), and the length-normalized curves converge smoothly, up to reparametrization, to the \(|m|\)-covered circle centered at the origin. In physical time \(L(t)^4/t\to 2(2\pi m)^4\). For \(N\ge6|m|\) the hypothesis includes a neighborhood of the corresponding circle within the symmetry class. For \(N\ge9|m|\) the explicit initial bound \(B(0)\le16\) suffices.

## Propagation of the symmetry

Parametrize the initial curve by constant speed on \(\mathbb R/\mathbb Z\). By integrating its Frenet equation across each cell, its unit tangent rotates by the constant angle \(\mu\) under \(u\mapsto u+1/N\). Hence \(X(0,u+1/N)=gX(0,u)\) for a single orientation-preserving Euclidean isometry \(g(z)=e^{i\mu}z+c\). Now \(g^{-1}X(t,u+1/N)\) and \(X(t,u)\) solve the same pure normal flow with the same parametrized initial immersion. Smooth uniqueness gives equality at each time. This is the one use of parabolic uniqueness in propagating the symmetry. In particular the material speeds repeat, each material cell has arclength \(\ell=L/N\), and the arclength curvature has period \(\ell\). Conservation of signed turning gives \(\int_{\text{cell}} k\,ds=\mu\). Global smooth existence and uniqueness here are Theorem 1.1 of [Miura and Wheeler](https://arxiv.org/html/2404.12619v3#S1).

## The invariant upper bound

Use one unit interval \(x=s/\ell\). At a fixed time put
\[
 K(x)=\ell k(\ell x),\quad f=K''+\tfrac12 K^3,\quad
 Q=\int_0^1(K')^2,\quad M=\max_{[0,1]}|K|,\quad
 J=\int_0^1 Kf,\quad H=\int_0^1f^2.
\]
Then \(\int K=\mu,\ \int K^2=B,\ J=-Q+\tfrac12\int K^4\), where all unspecified spatial integrals are from 0 to 1. The force rescales by \(\ell^{-3}\), and \(ds=\ell\,dx\) on each of \(N\) identical cells. Consequently
\[
 E=\frac{NB}{2\ell},\quad D=-E'=N\ell^{-5}H,\quad
 L'=N\ell^{-3}J,\quad B'=\ell^{-4}(BJ-2H).
\]
The last identity differentiates \(2EL/N^2\) and requires no time derivative of moving arclength coordinates.

Periodicity and integration by parts give
\[
 K(x)-\mu=\int_0^1(s-\tfrac12)K'(x+s)\,ds,\qquad
 |K(x)-\mu|^2\le Q/12 .
\]
If \(J\ge0\), then \(Q\le BM^2/2\). At \(B=p^2\), this forces
\[
 p\le M\le|\mu|+Mp/\sqrt{24}.
\]
For \(p_-<p<p_+\), one has \(p(1-p/\sqrt{24})>|\mu|\) and \(p<\sqrt{24}\), a contradiction. Thus \(L'<0\) whenever \(p_-^2<B<p_+^2\); there \(B'<0\) also. Choosing any \(p\) in that interval of radii with \(p\ge\sqrt{B(0)}\) gives \(B(t)\le p^2\) for all \(t\), by the strictly inward derivative at the boundary. Equality at the initial time is allowed for a strict barrier.

Here is an explicit passage from the product bound to physical length. If \(L(t)>2L(0)\), take \(s<t\) with \(L(s)=L(t)/2\). From \(|L'|\le\sqrt{2ED}\) and \(E'=-D\), the Cauchy–Schwarz inequality in time gives \((L(t)-L(s))^2\le(t-s)(E(s)^2-E(t)^2)\). Hence
\[
 L(t)^4\le16t(E(s)L(s))^2\le4N^4p^4 t .
\]
Together with the other case \(L(t)\le2L(0)\), this yields the claimed length estimate. In particular the normalized clock \(\tau(t)=\int_0^t \ell(s)^{-4}\,ds\) tends to infinity.

## Entry and decay

Since \(p_-^2<6<p_+^2\), choose \(p_-^2<b<\min(7,p_+^2)\), and choose an upper barrier \(p\) with \(p>\max(\sqrt{B(0)},\sqrt b,p_-)\). If \(B(t)\ge b\) for all \(t\), then \(L'<0\) for all \(t\), so \(L\le L(0)\). Fix a point \(a\) on the current curve. The dilation identity \(\int(k_{ss}+k^3/2)\langle X-a,\nu\rangle\,ds=-E\) and \(|X-a|\le L\) give \(D\ge E^2/L^3\). Cauchy–Schwarz and the nonzero signed turn give \(EL\ge2\pi^2m^2\). Therefore \(D\ge4\pi^4m^4/L(0)^5>0\) forever, contradicting \(\int_0^\infty D\,dt\le E(0)\). There is thus a finite time after which \(B\le b\), using the same inward boundary at \(\sqrt b\).

For \(B\le7\) set \(V=B-\mu^2=\int(K-\mu)^2\) and \(Y=2H-BJ\). We claim \(Y\ge V/100\) on these time slices. If \(V=0\), \(K\) is constant and \(Y=0\). Otherwise suppose \(Y\le V/100\). Since \(H\ge0\), the formula for \(J\) gives \(Q\le BM^2/2+V/(100B)\le 7M^2/2+1/100\). The point evaluation bound gives
\[
 M\le\sqrt{3/2}+\sqrt{7/24}\,M+1/\sqrt{1200}
 <5/4+(11/20)M+1/32,
\]
so \(M<3\).

Put \(h=K-\mu,\ a=\int f=\frac12\int K^3,\ g=f-a,\ z=\|g\|_2\). The periodic Wirtinger inequality applied to both \(h\) and \(h'\) gives \(\|h''\|_2\ge4\pi^2\sqrt V\). Subtracting the mean is an orthogonal projection in \(L^2\), so \(\|K^3-\int K^3\|_2\le\|K^3-\mu^3\|_2\le3M^2\sqrt V\). Consequently \(z\ge(4\pi^2-\frac32 M^2)\sqrt V\ge22\sqrt V\). Also \(2a-B\mu=\int(K+\mu)h^2\), \(|a|\le MB/2\), and \(|a(2a-B\mu)|\le BM^2V\le63V\). Expanding the squares yields
\[
 Y=a(2a-B\mu)+2z^2-B\int h g
 \ge -63V+2z^2-7\sqrt V z\ge751V,
\]
contrary to \(Y\le V/100\). Integrating \(dV/d\tau=-Y\le -V/100\) proves \(V\to0\).

To use exactly the stability theorem of the original paper, one needs smallness of the derivative of curvature. The integral of \(Y=-dB/d\tau\) from entry to infinity is finite, so there are \(\tau_j\to\infty\) with \(Y(\tau_j)\to0\). Since \(Y\ge2\|f\|_2^2-B^{3/2}\|f\|_2\), \(\|f\|_2\) is bounded along this sequence. Integration by parts gives \(Q\le\sqrt B\|f\|_2+BM^2/2\). The point estimate once again gives \(M\le C+\sqrt{7/24}M\), so \(M\) and \(\|K''\|_2\le\|f\|_2+M^2\sqrt B/2\) are bounded on the sequence. Thus \(Q=-\int hK''\le\sqrt V\|K''\|_2\to0\). The full-curve smallness quantity in Theorem 1.2 equals \(L^3\int k_s^2\,ds=N^4Q\), which tends to zero for the fixed orbit. Restarting there gives smooth convergence after length normalization. Finally, write \(\widehat{k}=Lk\) in unit-length arclength \(\sigma=s/L\). Smooth convergence implies \(\widehat{k}\to2\pi m\), \(\partial_\sigma\widehat{k}\to0\). Then
\[
 (L^4)'=4\int_0^1\big(-|\partial_\sigma\widehat{k}|^2+\widehat{k}^4/2\big)\,d\sigma
 \longrightarrow 2(2\pi m)^4.
\]
Time averaging proves the asserted leading coefficient. [Miura and Wheeler, Theorem 1.2](https://arxiv.org/html/2404.12619v3#S1.SS1)

## Initial data with large full-curve curvature oscillation

For \(m=1,\ N\ge9\), prescribe unit-speed tangent \(T(u)=\exp(i[2\pi u+\frac12\sin(2\pi Nu)])\). Its integral over one full period vanishes by summing the rotated displacements of \(N\) cells. Integrating \(T\) therefore gives a smooth closed immersion of length one and turning number one. Its cell energy and two full-curve oscillations are
\[
 B(0)=(2\pi/N)^2+\pi^2/2<16,\qquad
 L\int(k-\bar k)^2\,ds=\pi^2N^2/2,\qquad
 L^3\int k_s^2\,ds=2\pi^4N^4 .
\]
The explicit barrier \(p=4\) works because \(4-16/\sqrt{24}>2\pi/9\). These examples eventually exceed every fixed one-turn bound on either full-curve smallness quantity. A second harmonic of sufficiently small fixed amplitude and generic phase preserves the strict margin and the rotation symmetry, so reflection symmetry is unnecessary. The full-curve hypotheses being compared are (1.1) of [Miura and Wheeler](https://arxiv.org/html/2404.12619v3#S1.SS1) and (1.4) of [Andrews and Wheeler](https://arxiv.org/html/2509.11129v1#S1).

## Formal verification

Lean proves the pointwise estimate, the negative flux at a strict barrier, the true material rate, the invariant energy-length bound and fourth-root growth. It also verifies that the material shift and plane rotation transform a smooth normal flow into another, that their speeds and curvatures transform intrinsically, and that each of the resulting material cells has arclength exactly \(L/N\). The resulting theorem accepts the position symmetry at time zero after centering at the rotation center, plus the explicitly stated smooth uniqueness hypothesis supplied by Miura–Wheeler Theorem 1.1. It derives the symmetry on every later slice. The finite time of entry, curvature decay, and application of smooth circle stability are proved in the manuscript. [Length and barrier proof](../../LengthGrowth/ActualFlow/RotationalCell.lean) · [Initial symmetry proof](../../LengthGrowth/ActualFlow/RotationalPropagation.lean)
