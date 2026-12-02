# A fixed-time certificate using the normal residual of an approximate path

Let \(A(r)\) be any smooth family of regular closed immersed plane curves, \(0\le r\le T\), \(T>0\). Let \(X\) be the genuine free elastic flow from \(A(0)\). Use physical time and arclength on each individual slice. Write
\[
 R(r)=\partial_r A(r)\cdot N_{A(r)}+F_{A(r)},\qquad
 E_r=\tfrac12\int k_{A(r)}^2\,ds .
\]
With \(\Phi\) the increasing function in the [intrinsic stability estimate](IntrinsicStability.md), set
\[
 B=\int_0^T (T-r)^{-1/8}\Phi\big(E_r(T-r)^{1/4}\big)
                 \|R(r)\|_{L^2(ds_{A(r)})}\,dr.
\]
Then there are orientation-preserving parametrizations of the two terminal images for which their uniform pointwise distance is at most \(B\). In particular, if the minimum of the approximate terminal height exceeds the maximum of the initial height by more than \(B\) in a fixed unit direction, the genuine two slices lie strictly on opposite sides of a line. All quantities on the right use the approximate path. Any computable upper bound on the displayed integral suffices. This gives an a posteriori criterion, without a value of that integral for a proposed positive trajectory.

**Proof.** For \(0\le r\le T\), start a genuine solution from \(A(r)\) for duration \(T-r\). Its terminal image \(\Gamma(r)\) joins \(X(T)\) to \(A(T)\). Smooth existence and smooth dependence on compact time intervals in a strictly parabolic gauge give the required differentiability for smooth input. To compute the derivative of \(\Gamma(r)\) at an interior \(r\), start the flow from \(A(r)\) for a short duration \(h>0\). Compare this advanced initial curve with \(A(r+h)\); both are to be advanced for the same remaining duration \(T-r-h\). By the flow law the first gives \(\Gamma(r)\). At \(h=0\) the normal part of the derivative of the difference of the two initial curves is exactly \(R(r)\). Equivalently, differentiating the autonomous flow law gives the derivative with respect to the initial curve applied to \(\partial_r A\) minus the image of the generator under that same derivative. Compositions with orientation-preserving diffeomorphisms change only tangential terms. The infinitesimal estimate in the intrinsic stability proof therefore bounds the normal speed of \(\Gamma(r)\) in \(L^\infty\) by the integrand in \(B\).

Parametrize the terminal family along \(r\) to cancel its tangential velocity, as in the proof of the finite-family stability estimate. For a smooth regular family this uses the scalar ordinary differential equation on the parameter circle. The velocity at each fixed label then has norm at most the integrand. This bound is integrable at \(T\): the energies and residuals are bounded on the compact path, the function \(\Phi\) is bounded on the relevant compact range, and the singular factor has exponent \(1/8<1\). Integrating first up to \(r<T\) and then taking the limit gives the claimed distance and strict support transfer. One can equivalently take the smooth endpoint gauge for all \(r\in[0,T]\); the bound is only required on its interior.

For piecewise smooth approximate paths with finitely many break times, continuity of the path as a smooth immersion up to reparametrization at those times suffices. Apply the same estimate on each subinterval with the **common** target time \(T\), and add the budgets. A known initial positional error can instead be treated by an initial smooth connecting family of regular immersions of energy at most \(e\); its additional budget is \(T^{-1/8}\Phi(eT^{1/4})\) times its initial normal \(L^2\) path length. A floating-point time history requires a continuously defined path, bounds on its residual including all spatial frequencies, and certified bounds on its extreme endpoint heights to use this criterion.

Lean verifies the last support-transfer step with an arbitrary integrable upper envelope and a terminal path differentiable on the open time interval. Its proof controls every label, and allows a singular but integrable bound at the terminal time. The identification of the derivative with propagation of the normal residual and the numerical size of \(\Phi\) come from the written geometric argument. [PathResidualTransfer.lean](../../Migration/PathResidualTransfer.lean)

