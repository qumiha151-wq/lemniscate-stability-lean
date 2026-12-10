# The sharp length constant from the initial radial profile

Let a smooth forward closed immersion move by the free elastic normal velocity. Assume that relative to the origin its initial position, written in the polar angle \(u\), is

\[
 X(0,u)=R_0(1+h_0(u/m))e^{iu},
 \qquad R_0>0,\qquad 0<m,\qquad P=2\pi m .
\]

Here \(P\) is the material period and \(h_0\) is smooth and \(2\pi\)-periodic. With the integral Fourier coefficients on one period, assume

\[
 M_1(h_0)=\sum_{n\in\mathbb Z}(1+|n/m|)\,|\widehat h_0(n)|<2^{-22}.
\]

Then the physical material length obeys

\[
 \lim_{t\to\infty}\frac{L(t)^4}{t}=2(2\pi m)^4 .
\]

The verified entry is InitialPolar.sharp_length in LengthGrowth.RadialWiener.Coefficients. The curve is a ForwardImmersion, whose spatial jets through order four are continuous up to its initial slice. The evolution law is the actual IsNormalFEF equation. The assumptions impose no energy or curvature threshold on the initial curve. The unrestricted fourth-root length conjecture for arbitrary smooth closed immersions remains open.

The companion theorem InitialPolar.length_error gives a bound valid at every \(t>0\),

\[
 \left|\frac{L(t)}{(R_0^4+2t)^{1/4}}-2\pi m\right|\le 2\pi m\,M_1(h_0).
\]

It follows by integrating the reconstructed radial height and slope bound over the full angular period. The sharp limit additionally uses decay of the slope moment.

To propagate the initial radial representation, take the set of times on which the physical radius and determinant \([X,X_u]\) are everywhere positive. This set is open by compactness of the material parameter circle. On every preceding closed slab the initial angle extends uniquely, with its original labels, to a smooth interior polar parameter and inverse. The resulting radius and its first three angular derivatives have a continuous trace at time zero. Normalize by \(R(t)=(R_0^4+2t)^{1/4}\) and use native time \(\tau(t)=\tfrac12\log(1+2t/R_0^4)\). The true free elastic normal equation and the nonlinear Fourier estimate give \(M_1(h(\tau(t)))\le M_1(h_0)\). The finite-chart first-loss theorem therefore extends polar coordinates through every candidate finite endpoint. This proves InitialPolar.global_transverse and InitialPolar.global_atlas using only the prescribed initial norm and the evolution.

For the asymptotic statement, restrict the single global atlas to each finite slab. Normalization produces literally the same scalar function on all such restrictions. At every positive native time it solves the fourth-order radial equation, is positive after adding one, and is jointly smooth. The estimate at native time one supplies a strictly small value from which to restart the existing nonlinear decay theorem. A smooth positive time change that agrees with \(s\mapsto1+s\) for \(s\ge0\) gives a globally smooth auxiliary function for that theorem. This change samples only positive times of the actual immersion. Finally the orientation-preserving periodic change of label identifies its polar length with the physical material length, yielding the stated sharp constant.
