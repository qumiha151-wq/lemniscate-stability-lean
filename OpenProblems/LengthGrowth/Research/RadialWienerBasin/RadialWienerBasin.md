# A high-bending basin for the expanding circle under free elastic flow

Let \(m\ge1\) and let the polar angle \(y\) have period \(2\pi m\).
For the coefficients of a periodic function \(h(y)=\sum_{n\in\mathbb Z}h_n e^{iny/m}\), put
\[
 \|h\|_j=\sum_n(1+|n|/m)^j|h_n|.
\]
The universal choice \(\varepsilon=2^{-22}\), independent of \(m\), has the
following property. Suppose the initial closed smooth immersed curve can
be parametrized as \(O+R_0(1+h_0(y))e^{iy}\), with \(R_0>0\) and
\(\|h_0\|_1<\varepsilon\). Then its smooth free elastic flow satisfies
\[
 \lim_{t\to\infty}\frac{L(t)^4}{t}=2(2\pi m)^4,\qquad
 \lim_{t\to\infty}L(t)\int k^2ds=(2\pi m)^2 .
\]
In particular \(EL\) is bounded along the entire individual trajectory.
The shapes converge smoothly to the \(m\)-covered circle after length
normalization and reparametrization. Reversing the parameter gives the
corresponding claim for negative turning. The hypothesis concerns the
initial radial position and slope. Curvature, curvature derivatives and
geometric symmetry are unrestricted.

## The radial equation

Write \(R=(R_0^4+2t)^{1/4}\) and \(\tau=\tfrac12\log(1+2t/R_0^4)\), so
\(d\tau/dt=R^{-4}\). Use polar angle as the spatial parameter while it is
a positive coordinate, and put \(X=O+Rr(y,\tau)e^{iy}\), \(r=1+h\).
Write \(p=r_y,\ q=r_{yy},\ c=r_{yyy},\ d=r_{yyyy}\). For the
dimensionless immersion \(re^{iy}\), set \(W=r^2+p^2\) and
\(A=r^2+2p^2-rq\). Its first two derivatives are
\(e^{iy}(p+ir)\) and \(e^{iy}(q-r+2ip)\). It has speed \(\sqrt W\),
signed curvature \(k=A W^{-3/2}\), and inward normal with radial component
\(-r/\sqrt W\). Taking the normal component of the time derivative gives
\[
 r_\tau=\frac{\sqrt W}{r}(k_{ss}+k^3/2)-\frac r2,\qquad
 \partial_s=W^{-1/2}\partial_y .
\]
Differentiating gives the rational expression
\[
 r_\tau=\frac{2W^2 A''-7W W'A'-3W W''A+9A(W')^2+A^3}{2rW^4}-\frac r2 .
\]
Here \(A'=2rp+3pq-rc,\ A''=2p^2+2rq+3q^2+2pc-rd\),
\(W'=2rp+2pq\), and \(W''=2p^2+2rq+2q^2+2pc\).

The full linear part is \(-d-\tfrac52q-2h\). The Fourier damping symbol
\(\lambda(\xi)=\xi^4-\tfrac52\xi^2+2=(\xi^2-\tfrac54)^2+\tfrac7{16}\)
satisfies \(\lambda(\xi)\ge(1+|\xi|)^4/256\). For \(|\xi|\le2\) this
follows from \(7/16\ge81/256\). For \(|\xi|\ge2\) use
\(\xi^4\ge4\xi^2\) and \((1+|\xi|)^4\le16\xi^4\).

Write the remainder after removing the linear part as
\[
 N(h)=\frac{Q(h,p,q,c,d)}{2(1+h)(1+2h+h^2+p^2)^4}.
\]
Each monomial \(h^\alpha p^\beta q^\gamma c^\delta d^\eta\) of \(Q\)
has degree at least two and satisfies \(\gamma+2\delta+3\eta\le3\).
One can check the second property directly in the displayed rational
formula before expansion. The constant and linear terms cancel by the
displayed linearization. The exact expanded integer polynomial contains
120 nonzero terms and is provided with a machine-checked identity.

## Absorbing all nonlinear terms with an initial slope bound

Write \(w(\xi)=1+|\xi|\). For a product of \(k\ge1\) factors
\(\partial_y^{j_i}h\) satisfying \(\sum_i(j_i-1)_+\le3\), use the input
frequencies \(\xi_i=n_i/m\). With \(M=\max_i w(\xi_i)\),
\[
 w\Big(\sum_i\xi_i\Big)\prod_i|\xi_i|^{j_i}
 \le k M^4\prod_i w(\xi_i)
 \le k\sum_a w(\xi_a)^4\prod_i w(\xi_i).
\]
Summing the absolute Fourier convolutions factors each marked summand
into \(\|h\|_5\|h\|_1^{k-1}\). Therefore the product norm in
\(\|\cdot\|_1\) is at most \(k^2\|h\|_5\|h\|_1^{k-1}\). For the
infinite series use monotone convergence of the absolute majorant
over increasing finite input frequency sets.

Expand \((1+h)^{-1}\) and \((1+2h+h^2+p^2)^{-4}\) at the origin.
They add factors with at most one derivative, so the same product bound
applies term by term. More explicitly, let \(Q_*(z)\) sum the absolute
coefficients of \(Q\), weighted by \(z^\mathrm{degree}\). A scalar
majorant for the total absolute coefficients at each degree is
\[
 B(z)=\frac{Q_*(z)}{2(1-z)(1-2z-2z^2)^4}=\sum_{k\ge2}b_k z^k .
\]
It converges in a neighborhood of \(z=1/8\), where both displayed
denominators are positive. Summing the 120 coefficients as rational
numbers gives \(Q_*(1/8)<17/8\), hence \(B(1/8)<5\).
For \(0\le z\le 2^{-22}\) and \(k\ge2\), the inequalities \(k^2\le4^k\)
and \(4z\le1/8\) give \(k^2 z^{k-1}\le1024z(1/8)^k\).
Therefore \(\sum_{k\ge2} k^2 b_k z^{k-1}\le 5120 z<1/512\). This also justifies
using the geometric expansions for the pointwise denominators. Whenever
\(\|h\|_1\le\varepsilon\), absolute convergence in the Wiener norm gives
\(\|N(h)\|_1\le\|h\|_5/512\), with no bound assumed on \(\|h\|_5\).

On every compact smooth time interval in the polar chart, \(h\) and
\(h_\tau\) have rapidly decaying Fourier coefficients uniformly. Each
mode solves \(h_n'+\lambda(n/m) h_n=N_n\). Its modulus is locally
absolutely continuous with
\((|h_n|)'+\lambda(n/m)|h_n|\le |N_n|\) almost everywhere, also on
its zero set. Uniform summability permits integration and summation.
On the small-norm interval this yields
\[
 \frac d{d\tau}\|h\|_1 + \frac1{512}\|h\|_5 \le 0
 \quad\text{almost everywhere}.
\]
Thus \(\|h(\tau)\|_1\le e^{-\tau/512}\|h_0\|_1\).
The norm is continuous there, and the strict initial inequality rules
out a first exit through \(\varepsilon\).

## Continuation and the physical observables

Use the global smooth immersed solution of the free elastic flow. Suppose
its polar chart has a first finite endpoint \(T\). Use any smooth material
coordinate \(u\) on the compact parameter circle. Its speed has a positive
minimum near \(T\). The radius is bounded below by \(R(1-\varepsilon)\), and
the positive angular derivative satisfies
\[
  y_u=\frac{|X_u|}{R\sqrt{r^2+r_y^2}}.
\]
The estimates \(|r|\le1+\varepsilon,\ |r_y|\le\varepsilon\) bound
the denominator uniformly at finite \(T\). Both positivity bounds
persist across \(T\) by smoothness. The lifted angular map still
increases by \(2\pi m\) in one circuit, so it gives a smooth
spacetime coordinate through \(T\). With the origin of \(y\) fixed by
continuation, the smooth coefficients extend to \(T\), and their
\(\|\cdot\|_1\) norm there is the limit from below. This contradicts a
first finite chart endpoint. This argument also applies to multiple
covers because the lifted angular map is a diffeomorphism to the circle
of circumference \(2\pi m\). Global existence and smooth uniqueness
are given by Miura and Wheeler. [Theorem 1.1](https://arxiv.org/html/2404.12619v3)

Since \(r\to1\), \(r_y\to0\) uniformly,
\(L/R=\int_0^{2\pi m}\sqrt{r^2+r_y^2}\,dy\to2\pi m\). This gives the
stated length limit directly. Integrating the differential inequality
also gives \(\int_0^\infty\|h\|_5\,d\tau<\infty\), hence times
\(\tau_j\to\infty\) with \(\|h(\tau_j)\|_5\to0\). At those times the
rescaled graph tends to the circle in \(C^5\), so the scale-invariant
quantity \(L^3\int k_s^2ds\) tends to zero. Restarting at a sufficiently
late such slice gives smooth convergence of the normalized curve by
circle stability. In particular \(L\int k^2ds\to(2\pi m)^2\).
[Miura and Wheeler, Theorem 1.2](https://arxiv.org/html/2404.12619v3)

## Asymmetric one-turn examples with arbitrarily large bending

Take \(m=1,\ R_0=1\) and
\[
 h_N(y)=b\cos(5y)+c\cos(8y+\pi/4)+\frac{\eta}{N}\cos(Ny)
\]
with \(N>40\) an integer and \(b,c,\eta>0\) such that
\(6b+9c+2\eta<\varepsilon\). These are embedded radial graphs. Their
initial norm is smaller than \(\varepsilon\) for every \(N\).
The first Fourier harmonic of \(r^3\) vanishes since no sum of at most
three elements of \(\{0,\pm5,\pm8,\pm N\}\) equals \(1\). The area
centroid of the enclosed domain is therefore the origin, by polar
integration. Every rigid symmetry fixes that centroid. Frequencies 5 and
8 exclude all nonidentity rotations. Reflection in a line of angle
\(\alpha\) would require both \(5\alpha\in\pi\mathbb Z\) and
\(8\alpha+\pi/4\in\pi\mathbb Z\), which are incompatible. The curves
have no nonidentity rigid symmetry.

Their speed and radius stay bounded above and away from zero uniformly
in \(N\). From \(k\,ds=A/W\,dy\) and
\(q=-\eta N\cos(Ny)+O(1)\), with the error uniform in \(N\), one obtains
\(\int|k|\,ds\ge c_1\eta N-c_2\) for positive constants independent of
\(N\). Squaring and applying Cauchy–Schwarz gives
\(L\int k^2ds\ge(c_1\eta N-c_2)^2\) for all sufficiently large \(N\).
Thus these data eventually exceed any prescribed bending threshold
while remaining in the basin. Each graph has an open neighborhood in
the radial \(\|\cdot\|_1\) topology satisfying the same strict criterion.

The unrestricted fourth-root growth question also includes curves that
admit no such small radial graph representation. The estimate here
proves the conclusion for the stated initial class.

## Extent of formal verification

The accompanying Lean files derive the normalized radial equation from
the actual normal motion of the planar polar immersion. They check the
120-term remainder, the damping symbol for every real frequency, the
product estimate for finite and absolutely summable infinite spectra,
and the integrated damping inequality for every complex mode, including
modes that pass through zero. The verification record identifies every
file included in the cumulative length audit.

The formal steps still to connect are the degree expansion of the full
rational nonlinearity in the Fourier norm, projection of the spacetime
equation onto the Fourier modes, continuation of the polar chart, and
recovery of the physical limits. The proof of the initial-data theorem
and its asymmetric high-bending examples is supplied above in writing.
