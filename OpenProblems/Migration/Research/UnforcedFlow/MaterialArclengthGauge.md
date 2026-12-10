# Moving material coordinates for a closed elastic flow

Let \(\gamma(t,u)\) be a smooth periodic plane immersion on an open time
set \(J\), with normal velocity \(-\mathcal F\), where
\(\mathcal F=k_{ss}+k^3/2\) and \(s\) denotes arclength.

### Joint smoothness of material arclength

The signed arclength from the fixed label \(0\) to any material label \(u\)
is the jointly smooth function
\[
S(t,u)=\int_0^u |\partial_y\gamma(t,y)|\,dy .
\]
The theorem applies more generally to any jointly smooth scalar integrand
\(f(t,y)\). The differential of its spatial primitive at \((t,u)\) acts by
\[
(a,b)\longmapsto a\int_0^u\partial_t f(t,y)\,dy+b f(t,u).
\]
For continuity, restrict the time coordinate to \(J\) and use continuity of
the parameter-dependent interval integral with a moving upper limit. The
fixed-interval derivative under the integral gives the first partial
derivative. The fundamental theorem of calculus gives the second. They are
continuous on the open domain, hence determine the Fréchet derivative.
Induction on the order of differentiability applies the same argument to
\(\partial_t f\). The Lean entries are
\(\mathrm{MaterialGauge.spatialPrimitive\_smooth}\) and
\(\mathrm{MaterialGauge.material\_arclength\_smooth}\).

### Invariance under moving positive labels

Let \(u=q(t,x)\) be jointly smooth, with \(q_x>0\), satisfying
\(q(t,x+P)=q(t,x)+P_0\) for the new and original parameter periods.
For \(\widetilde\gamma(t,x)=\gamma(t,q(t,x))\), its speed is
\(q_x|\gamma_u|\circ q\). In the arclength derivative of every pulled-back
field the factor \(q_x\) cancels. This identifies the tangent, normal,
curvature, its first two arclength derivatives, and \(\mathcal F\) with
their pullbacks. The actual time derivative satisfies
\[
\partial_t\widetilde\gamma=(\partial_t\gamma)\circ q+
q_t\,(\partial_u\gamma)\circ q .
\]
The second summand is tangent to the curve. Thus the normal velocity
of \(\widetilde\gamma\) equals \(-\mathcal F[\widetilde\gamma]\).
\(\mathrm{MaterialGauge.LabelMap.elastic}\) constructs the reparametrized
immersion and proves its normal equation.

### Application still required

For each fixed time the existing material arclength order isomorphism
supplies an inverse of \(S(t,\cdot)\). To apply these results to an arbitrary
member of the proposed closed migration family, one must still identify
this slice inverse as a jointly smooth spacetime map. A natural candidate
for the uniform label is \(q(t,x)=S(t,\cdot)^{-1}(L(t)x/(2\pi))\).
The derivative of \((t,u)\mapsto(t,S(t,u))\) is triangular with positive
second diagonal entry. Joint inverse regularity and matching this map with
the labelled initial immersion and its periodic angle are remaining steps.
The present statements concern smooth flows that satisfy the elastic
normal equation; they do not establish a migrating elastic flow.
