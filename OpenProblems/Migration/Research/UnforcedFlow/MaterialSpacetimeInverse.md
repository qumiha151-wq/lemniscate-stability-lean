# Uniform arclength in a smooth family of closed elastic curves

Suppose \(\gamma(t,u)\) is a smooth family of periodic plane immersions
on an open physical time interval \(J\). Let \(P_0>0\) be its parameter
period. Write \(g=|\gamma_u|>0\), \(S(t,u)=\int_0^u g(t,v)\,dv\), and
\(L(t)=S(t,P_0)\). The signed integral is defined on the whole real line.
On each slice \(S(t,\cdot)\) is a strictly increasing bijection of
\(\mathbb R\). Denote its global inverse by \(U(t,s)\).

### Smoothness of the global inverse

Joint smoothness of \(S\) was proved in the material arclength note. The
differential of \((t,u)\mapsto(t,S(t,u))\) sends \((h,k)\) to
\[
\left(h,\;h\int_0^u g_t(t,v)\,dv+k g(t,u)\right).
\]
The positive entry \(g(t,u)\) makes this linear map invertible. At every
point the smooth inverse function theorem gives a smooth local inverse.
The explicit slice identity \(U(t,S(t,u))=u\) holds in a neighborhood of
that point. By local uniqueness of an inverse, the second component of the
local inverse agrees near the image point with \(U\). The second slice
identity \(S(t,U(t,s))=s\) covers all target points with \(t\in J\).
The Lean theorem \(\mathrm{MaterialGauge.invArc\_joint\_smooth}\) therefore
applies to the actual order inverse already used on a single slice.

### Changing the parameter period

For any \(P>0\) put \(\rho(t)=L(t)/P\) and \(q(t,x)=U(t,\rho(t)x)\). Then
\[
q(t,x+P)=q(t,x)+P_0,\qquad
q_x(t,x)=\frac{\rho(t)}{g(t,q(t,x))}>0.
\]
Consequently \(\gamma(t,q(t,x))\) is a jointly smooth \(P\)-periodic
immersion of speed \(\rho(t)\) at every label. It satisfies the original
elastic normal velocity equation when \(\gamma\) does, by invariance under
moving positive labels. The map \(q(t,\cdot)\) is onto and fixes every
label at any launch slice that already has uniform speed and period \(P\).

### The normalized family

Take \(P=2\pi\) and fix any anchor \(a\in J\). After the canonical
arclength conversion, the smooth time-dependent label shift from the
native gauge theorem sets the spatial mean tangential speed to zero.
The resulting immersion has period \(2\pi\), speed \(L(t)/(2\pi)\),
the same image as the original curve at every time, and the true elastic
normal velocity. At the anchor the shift vanishes, so the initial
parametrization is exactly \(x\mapsto\gamma(a,q(a,x))\). These conclusions
are combined in \(\mathrm{MaterialGauge.normalized\_immersion}\).

This construction starts with a smooth immersed elastic evolution on an
open time interval. Applying angular uniqueness to a particular migration
candidate also requires a compatible periodic real tangent lift, its
native-time launch data, and comparison with the independently specified
trajectory. The coordinate construction alone supplies no migrating
example.
