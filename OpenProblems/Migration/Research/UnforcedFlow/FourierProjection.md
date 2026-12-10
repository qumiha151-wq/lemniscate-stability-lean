# From a moving curve to its angular Fourier coefficients

In uniform arclength coordinates of period \(2\pi\), let \(\rho=L/(2\pi)>0\), let \(\theta\) be a differentiable real lift of the unit tangent, and let \(s\) denote geometric arclength. For a smooth immersion moving with physical normal velocity \(-F\), \(F=k_{ss}+k^3/2\), the angle at a fixed parameter satisfies

\[
  \partial_t\theta=kV_{\mathrm{tan}}-\partial_s F.
\]

The Lean proof differentiates the unit normal of the actual immersion. If \(v,w,j,l\) are the first four angular derivatives in the uniform spatial coordinate \(x\), then \(\partial_s F=(l+3v^2w/2)/\rho^4\). In the tangential gauge \(V_{\mathrm{tan}}=(P-vw)/\rho^3\), the native clock \(dt/d\tau=\rho^4\) therefore gives

\[
  \partial_\tau\theta=-l-\tfrac52 v^2w+vP .
\]

The result holds for the prescribed tangential value at the point of evaluation. The migration argument chooses \(P=D(w^2-v^4/2)\), where \(D\) removes the spatial mean and takes the zero-mean periodic primitive. Existence of this coordinate and gauge for a family of geometric launch curves is a separate step. [Physical angle rate](../../Migration/RestartDuhamelGeometricRate.lean) · [Force gradient and change of time](../../Migration/RestartDuhamelNative.lean)

For a periodic spatial function \(f\), the formalization takes the normalized Fourier coefficient from its defining integral over \([0,2\pi]\). If \(\theta_\tau=N-\theta_{xxxx}\) holds pointwise, differentiation inside this integral and four periodic integrations by parts give

\[
 \frac{d}{d\tau}\big((1+n^2)\widehat\theta_n\big)
   =(1+n^2)\widehat N_n-n^4(1+n^2)\widehat\theta_n
\]

at every integer \(n\), including zero. Joint continuity on the open time interval times the compact spatial period supplies the local bound needed to differentiate the integral. [Integral and spatial multipliers](../../Migration/RestartDuhamelModes.lean) · [Projection of the PDE](../../Migration/RestartDuhamelProjection.lean)

On a closed launch interval \([0,h]\), denote by \(M\) a common supremum bound for \(\lvert\theta_{xxxx}\rvert\). The coefficients for \(n\ne 0\) obey

\[
  (1+n^2)\sup_{0\le\tau\le h}|\widehat\theta_n(\tau)|\le 2M/n^2.
\]

The zero mode is a continuous path on this compact interval. Summing the bounds constructs the actual trajectory in the time-dependent coefficient space used for [local existence and uniqueness](RestartDuhamel.md). If the spatial nonlinear term has the coefficients used in that integral equation, the trajectory satisfies the Picard identity on the entire closed interval. The differential equation is required only at interior times. [Construction of the coefficient trajectory](../../Migration/RestartDuhamelSlab.lean) · [Identification by the pointwise PDE](../../Migration/RestartDuhamelFromPDE.lean)
