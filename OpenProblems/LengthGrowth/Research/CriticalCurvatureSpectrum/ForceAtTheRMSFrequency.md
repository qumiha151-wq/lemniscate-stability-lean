# Force when the half-order curvature spectrum grows slower than the RMS period

Use the unit-period normalization and the unexpanded circular interval cover of [the curvature spectrum estimate](CriticalCurvatureSpectrum.md). Put \(h=H/q\), \(B=\int_0^1 w^2\). There is a universal constant \(C\) such that at every slice with \(q\ge32\) and \(B\le1/4\),
\[
                         \tfrac12-\sqrt B\ \le C h^{2/3}.                 \tag{1}
\]
Consequently a single smooth closed free elastic flow whose sufficiently high, growing products satisfy \(H\le C_0 q^\alpha\), for any \(0\le\alpha<1\), has
\[
 E(t)\longrightarrow0,\qquad
 L(t)=O\!\left((1+t)^{1/4}(1+\log(1+t))^{3/[2(1-\alpha)]}\right).
\]
The weaker condition \(H=o(q)\) at high growing slices suffices for \(L(t)=O_\eta((1+t)^{1/4+\eta})\) for all \(\eta>0\) and \(E(t)\to0\).

## Cubic concentration on the original circle

Take any level \(R\ge1\), and cover \(S_R=\{|u|\ge R\}\) by the unchanged native intervals of radius \(1/(qm)\) as in the previous proof, with centers in \(S_R\). Thus \(m\ge R\), and their multiplicity is at most five. The amplitude estimate gives \(\int_{-1}^1|v|^3\le C(1+\|f\|_2^{3/2})\) in the rescaled coordinates. A good interval has \(\int_I|u|^3\le C r m^3=Cm^2/q\le C H(I)/q\). On a bad interval the same integral is at most \(C_\eta rm^3\|f\|_2^2=C_\eta\int_I w^2/m^3\). Summing the two costs shows that
\[
 \int_{S_R}|u|^3 \le C(h+B/R^3), \qquad
 \int_{S_R}u^2 \le C(h/R+B/R^4).                                      \tag{2}
\]

## A smoothed bounded test for the weak force equation

Let \(z\) be the signed truncation of \(u\) to \([-R,R]\), and \(z_\epsilon\) its convolution on the circle with the periodization of a fixed smooth nonnegative unit-mass mollifier at scale \(\epsilon=s/q\). This definition applies also when \(\epsilon>1\). One has \(\|z_\epsilon\|_2\le1,\ \|z_\epsilon\|_\infty\le R,\ \|z_\epsilon''\|_2\le C\epsilon^{-2}\), by the \(L^1\) bounds of the periodized kernel and its second derivative. Further
\[
 \|z_\epsilon-z\|_2\le C\sqrt{\epsilon H}=C\sqrt{s h}.
\]
Indeed truncation contracts every spatial \(L^2\) increment, and Parseval bounds the squared increment of \(u\) over a signed shift \(v\) by \(C|v|H\), even if \(|v|>1\).

Since \(u^3 z\ge0\) everywhere and \(u^3 z=u^4\) on \(|u|\le R\), Cauchy–Schwarz and (2) give \(\int u^3z\ge1-C(h/R+B/R^4)\). On the same low-amplitude set, \( |u|^3\le R^2|u|\), so the error on replacing \(z\) by \(z_\epsilon\) is at most \(C R^2\sqrt{s h}\). On the complementary set (2) bounds that error by \(C R(h+B/R^3)\). Finally, \(\sqrt B\ge\int wz_\epsilon=\int u z_\epsilon''/q^2+\tfrac12\int u^3 z_\epsilon\). Using \(B\le1/4\) yields
\[
 \tfrac12-\sqrt B\le C\big(s^{-2}+R^2\sqrt{s h}+R h+R^{-2}\big).
\]
For \(0<h\le1\), setting \(s=R=h^{-1/9}\) gives the preliminary bound \(C h^{2/9}\). The following symmetric test improves its exponent.

## Sharpening the test by symmetric differences

Take an even, smooth, nonnegative, compactly supported mollifier of integral one on the real line, and periodize its rescaling \(\rho_\epsilon\). Write \(z=\operatorname{clip}_{[-R,R]}u\) for \(R\ge2\), \(g=z^3\), and \(z_\epsilon=\rho_\epsilon*z\). The clipping map is 1-Lipschitz and \(a\mapsto\operatorname{clip}_{[-R,R]}(a)^3\) is \(3R^2\)-Lipschitz. Evenness of the kernel and translation invariance give
\[
 \int g(z-z_\epsilon)=\tfrac12\int_{\mathbb R}\rho_\epsilon(y)
      \int_{\mathbb T}(g(x+y)-g(x))(z(x+y)-z(x))\,dx\,dy
      \le C R^2\epsilon H .
\]
Here \(\rho_\epsilon\) under the real-line integral denotes the original rescaled kernel. The last inequality follows from the unit-circle increment bound \(\int|u(x+y)-u(x)|^2dx\le C|y|H\). Furthermore \(|u^3-g|\le |u|^3{\bf1}_{\{|u|>R\}}\). The cubic tail (2) and \(|z-z_\epsilon|\le2R\) therefore give
\[
 \int u^3(z-z_\epsilon)\le C\{R^2\epsilon H+Rh+B/R^2\}.
\]
Since \(a^3\operatorname{clip}_{[-R,R]}(a)\ge2a^2-1\), one has \(\int u^3z\ge1\). On \(|a|\le R\) the pointwise inequality is \((a^2-1)^2\ge0\). Outside that interval \(R|a|\ge2\).

For the linear term, the difference-quotient characterization from the preceding note and truncation give \(\sum |n||\widehat z(n)|^2\le C H\). The mollification multiplier satisfies \(\sup_n |n|\,|\widehat\rho(\epsilon n)|\le C/\epsilon\). Parseval and Cauchy–Schwarz now give
\[
 \left|\int u z_\epsilon''\right|\le C\epsilon^{-1}
  \left(\sum_n |n||\widehat u(n)|^2\right)^{1/2}
  \left(\sum_n |n||\widehat z(n)|^2\right)^{1/2}
  \le C\epsilon^{-1}H .
\]
The zero mode is absent. The absolute summability of the paired series follows from the same bounds. Substituting the cubic and linear estimates in the weak force equation with \(\epsilon=s/q\) gives
\[
 \tfrac12-\sqrt B\le C\{h/s+R^2s h+Rh+B/R^2\}.
\]
For \(0<h\le1/8\) choose \(R=h^{-1/3}\) and \(s=1/R\); all four terms are bounded by \(C h^{2/3}\) since \(B\le1/4\). The remaining \(h\ge1/8\) are immediate by increasing \(C\). If \(h=0\), \(u\) is constant of modulus one, hence \(B=1/4\). This proves (1).

## Physical time

At a growing high slice \(A=\int uw\) satisfies \(2B\le A\le\sqrt B\). When \(h=o(1)\), (1) therefore forces \(B\to1/4\) and \(A\to1/2\). In the energy clock \(\xi=\log(E(0)/E(t))\),
\[
 0\le \frac{d\log q}{d\xi}
     =\frac{A}{4B}-\tfrac12
     \le\frac{1-2\sqrt B}{4\sqrt B}
     \le C h^{2/3}
\]
on all sufficiently high growing slices. Integrate on each excursion above a fixed threshold, allowing nonpositive derivatives on the rest of the excursion. With \(H\le C_0 q^\alpha\) this gives \(q^{2(1-\alpha)/3}\le C(1+\xi)\). With \(H=o(q)\) it gives \(\log q\le C_\eta+\eta\,\xi\) for any \(\eta>0\). The energy and half-length arguments of the preceding note now give the conclusions. In particular an orbit that grows faster than \(O((1+t)^{1/4+\eta_0})\) for some \(\eta_0>0\) must have a sequence of growing slices with \(q\to\infty\) and \(H\ge c(\eta_0)q\).

There is also an exact quarter-power criterion with a time-integrated hypothesis. Write \(\mathcal G_Q=\{t\ge0:q(t)>Q,\ q'(t)>0\}\) for any fixed \(Q\ge32\), and retain \(D=\int F^2 ds\). On every such slice (1) gives
\[
 \frac{d\log q}{d\xi}\le\frac{1/2-\sqrt B}{2\sqrt B}
       \le C\frac{(H/q)^{2/3}}{\sqrt B}.
\]
Here \(B=D L^2/(8E^3)>0\) and \(d\xi/\sqrt B=\sqrt{8ED}\,dt/L\). Integrating on excursions above \(Q\), dropping nonpositive derivatives, bounds \(\log(q(t)/\max\{Q,q(0)\})\) by a constant times the integral below up to time \(t\). Thus
\[
 \int_{\mathcal G_Q} (H/q)^{2/3}\,\frac{\sqrt{ED}}{L}\,dt<\infty
 \quad\Longrightarrow\quad
 \sup_{t\ge0} EL<\infty,\qquad L(t)=O((1+t)^{1/4}).
\]
In particular failure of the quarter-power bound forces divergence for every fixed \(Q\ge32\). The finiteness of this integral on every trajectory has not been established.

## Verification

Lean checks the lower bound for the cubic pairing with a bounded continuous test, the squared-increment bound for the cubically clipped symmetric translation form, and the periodic smooth elastic-force test with both integrations by parts. The native oscillator covering, averaging of the symmetric translations, Fourier multiplier estimate, choice of scales and resulting physical-time theorem above are written proofs. An unconditional upper bound on \(H\) along the required large-product slices remains open. [Lean statements and proofs](../../LengthGrowth/ActualFlow/TruncatedCurvatureForce.lean) · [Cumulative kernel audit](TruncatedCurvatureVerification.json)
