# The normalized tangential primitive of a smooth free elastic curve

Let \(\gamma(t,x)\) be a smooth periodic plane immersion on an open physical
time interval, with uniform parameter speed \(\rho(t)=|\gamma_x(t,x)|>0\).
For a parameter circle of period \(2\pi\), integration gives
\(\rho=L/(2\pi)\). Write \(s\) for arclength, \(k\) for signed curvature,
\(A\) for the tangential velocity, and
\(\mathcal F=k_{ss}+k^3/2\). The normal component of the velocity is
\(-\mathcal F\). Angle brackets denote the mean in \(x\) over one period.

Define the real, periodic geometric fields

\[
v=\rho k,\qquad w=\rho^2 k_s,\qquad U=\rho^3 A,\qquad
P=U+vw,\qquad H=w^2-\tfrac12v^4.
\]

The time derivative of the speed and the tangential component of the spatial
velocity derivative give \(U_x=\rho^3\rho_t-v\rho^3\mathcal F\).
Also \(v_x=w\) and \(w_x=\rho^3 k_{ss}\). The product rule now gives
\(P_x=\rho^3\rho_t+H\). Integrating this identity and integrating
\(vw=(v^2/2)_x\) give

\[
\rho^3\rho_t=-\langle H\rangle,\qquad
P_x=H-\langle H\rangle,\qquad \langle P\rangle=\rho^3\langle A\rangle .
\]

These identities hold for every uniform-arclength gauge. For the native
clock \(dt/d\tau=\rho^4\) the first identity becomes
\(\partial_\tau\log\rho=-\langle H\rangle\).

### Fixing the labels

Given a physical time \(a\) in the open interval, set
\[
\phi(t)=-\int_a^t\frac{\langle A(r,\cdot)\rangle}{\rho(r)}\,dr,\qquad
\widetilde\gamma(t,x)=\gamma(t,x+\phi(t)).
\]
The integrated quantity is smooth, by smooth differentiation under the
integral on a fixed compact parameter interval. The shifted immersion
inherits the uniform speed and elastic normal law. Its tangential speed
is \(A(t,x+\phi(t))+\rho(t)\phi'(t)\), whose spatial mean vanishes.
The relabelling equals the identity at \(a\). The Lean theorem is
\(\mathrm{NativeGauge.exists\_zero\_tangent\_gauge}\).

### Short-time identification of angular fields

For a real tangent lift \(T=e^{i\theta}\) in uniform coordinates, the
Frenet relations identify \(v=\theta_x\) and \(w=\theta_{xx}\).
In the zero-mean tangential gauge the geometric \(P\) is the zero-mean
periodic primitive of \(H-\langle H\rangle\). The native angular equation is
\[
\theta_\tau=-\theta_{xxxx}-\tfrac52\theta_x^2\theta_{xx}+\theta_x P .
\]
The smoothness of the geometric velocity, curvature and curvature gradient
gives joint continuity of the nonlinear term. The geometric Picard identity
follows by Fourier projection and integration of the angular equation.

The formal input \(\mathrm{GaugedLaunch}\) includes a smooth periodic
immersion with the elastic normal velocity, uniform speed, parameter period
\(2\pi\), and zero-mean tangential velocity. It also includes the clock and
a differentiable real tangent lift with four spatial derivatives. Its angular
field agrees at interior times with a supplied closed-slab field whose
value and fourth spatial derivative are jointly continuous. That field is
periodic as a scalar angle. For a lift with nonzero winding the missing
periodicity requires a separate treatment.

Theorems \(\mathrm{GaugedLaunch.fixed}\) and
\(\mathrm{GaugedLaunch.common\_angle}\) use the weighted Fourier Picard map
and the common positive interval proved in the accompanying short-time
note. Two such gauges with the same initial closed-slab angular field have
equal angular fields throughout a positive common prefix, including its
endpoints. For every interior native time and every parameter value their
real geometric lifts agree under their respective clocks.

The endpoint theorem `GaugedLaunch.common_from_physical_initial` assumes
pointwise equality of the two real geometric lifts at launch. It also
assumes each lift evaluated along its clock is forward continuous there
for each fixed parameter value. Interior matching and uniqueness of
one-sided limits identify the closed-slab initial traces, so the real lifts
agree pointwise on a common positive time interval. This gives local
identification of the normalized angular motion. Existence of a migrating
curve and uniqueness of unrestricted plane embeddings remain separate
questions.
