# The first possible loss of polar coordinates

Consider a smooth immersed solution \(X\) of the free planar elastic
flow with material period \(P\) and a fixed initial normalized polar
profile \(h_0\) of winding \(m>0\). Set \(M_1(h)=
\sum_{n\in\mathbb Z}(1+|n/m|)|\widehat h(n)|\), using the
\(2\pi\)-periodic angular variable \(x=y/m\).

Assume that \(M_1(h_0)<2^{-22}\). Suppose that a candidate first
breakdown time \(T>0\) is approachable from below by finite polar
charts tracing back to those same initial data. Then \(X\) admits a
positive smooth polar chart on an open time interval containing \(T\).
The previous endpoint lemma required explicit material inequalities
along the approaching slices. Here those inequalities follow from
the actual elastic normal velocity and the one bound on \(h_0\).

The finite-chart hypothesis has precise scope. For each sufficiently
close \(t<T\) there is a smooth time-dependent angular coordinate,
its inverse, and a positive smooth radius on a positive physical
time domain. The normalized radius \(1+h(\sigma,y/m)\) under the
reference scale \(R\), with \(R'=1/(2R^3)\) and \(\sigma'=R^{-4}\),
describes this chart back to the initial profile. The native time
coordinate covers \((0,\sigma(t))\). Only the profile and its third
spatial derivative must extend continuously to the initial slab,
where \(h(0)=h_0\) is smooth and periodic.

**Why the estimate reaches the endpoint.** An increasing
time-dependent change of material labels preserves the elastic
normal velocity. Its additional velocity is tangential. The force
transforms pointwise and substitution preserves the physical length.
The normalized radial equation can therefore be projected onto all
Fourier modes on an arbitrary finite chart. On a positive compact
subinterval, its actual nonlinear force satisfies the one-derivative
bound by \(M_5(h)/512\) while the slope mass is small. Summing the
mode dissipation and ruling out a first hit gives the initial bound
through the subinterval. Restarting at positive times tending to zero
uses the Fourier mass trace obtained from the third-derivative
continuity. In particular \(M_1(h(\sigma(t)))\le M_1(h_0)\).

Fourier inversion gives \(|h|+|\partial_yh|\le M_1(h)\) in the
physical polar angle. Hence \(|X|\ge R/2\) and
\(R|X_u|\le 8\operatorname{Im}(\overline X X_u)\) on the approaching
slices. The finite-time endpoint construction now gives the open
chart across \(T\). The Lean entry point is
LengthGrowth.RadialWiener.Coefficients.first_chart_loss_excluded.

The finite chart argument still requires constructing the first chart
with its one-sided spatial-jet trace from the raw initial immersion
and gluing the normalized finite charts across their overlaps. The
unrestricted fourth-root length question includes initial curves
outside the present small polar class.
