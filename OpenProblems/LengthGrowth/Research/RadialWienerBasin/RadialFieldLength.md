# Fourier projection and the length of the original radial field

The normalized angular variable is \(x=y/m\), where \(m>0\) is the
covering multiplicity and \(y\) is the physical polar angle. The periodic
spatial field \(H(\tau,x)\) has period \(2\pi\). Its integral coefficient
is Mathlib's \(\mathrm{fourierCoeffOn}_{[0,2\pi]}\) with character
\(e^{-inx}\).

The Lean theorem `project_radial_pde` projects the pointwise equation
\[
 H_\tau=N-m^{-4}H_{xxxx}-\tfrac52m^{-2}H_{xx}-2H
\]
onto every integer frequency, including zero. Differentiation under
the time-dependent spatial integral and periodic integration by parts
give \(C_n'=G_n-\lambda(n/m)C_n\) for actual integral coefficients
\(C_n=\widehat H_n\) and \(G_n=\widehat N_n\). The general spatial
identity \(\widehat{\partial_x^j H}_n=(in)^j\widehat H_n\) is checked
for every nonnegative integer \(j\).

The theorem `height_at_physical_angle` recovers
\(\operatorname{Re} H(\tau,y/m)\) from its actual coefficients throughout
the physical polar circle. Thus `field_length_limit` computes length
from the original position \(R(t)(1+\operatorname{Re}H(\tau(t),y/m))e^{iy}\).
For a smooth periodic field satisfying the displayed PDE, a strictly small
initial slope mass, and the small-radius bound on the Fourier coefficients
of \(N\), it gives \(L(t)^4/t\to2(2\pi m)^4\). The positive scale
satisfies \(R(t)^4=K+2t\) and \(\tau(t)\to\infty\).

The local summability and continuity of the mode paths used by that result
follow independently from `smooth_spectral_regularity`. For weight
\((1+|n|/m)^j\), it suffices that the field and its spatial derivative
of order \(j+2\) are jointly continuous and each time slice is smooth
and periodic. Every compact time interval has its own summable bound
with a \(|n|^{-2}\) tail. No global bound on a higher derivative is used.

To formalize the complete initial-data theorem in the [companion
manuscript](RadialWienerBasin.md), the remaining geometric and analytic
steps include continuation of the polar chart and the small-radius
Fourier estimate for the actual rational nonlinear force.
