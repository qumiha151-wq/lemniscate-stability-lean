# A uniform material displacement bound from the bending energy lost on a time interval

Let \(X_t=-F N\) be a smooth closed planar free elastic flow in the pure normal material gauge. Write \(E=\frac12\int k^2ds\), \(D=\int F^2ds=-E'\). Fix times \(s<t\), write \(h=t-s,\ \Delta=E(s)-E(t)\), and take \(r>0\) such that the period of every intermediate arclength slice is at least \(2r\). Then for **every material label** \(p\),
\[
 |X(t,p)-X(s,p)|
 \le {(\sqrt{E(s)}+\sqrt{E(t)})r^{3/2}\over\sqrt{20}}
       +\sqrt{h\Delta/(2r)}+\sqrt{E(s)h\Delta/2}. \tag{1}
\]
This gives an explicit bound on the motion of both extrema in every fixed direction and on the Hausdorff distance of the full curves. One may optimize \(r\) subject to the length condition. In particular whenever the minimizing \(r\) is admissible the first two terms are bounded by a universal multiple of \(E(s)^{1/8}(h\Delta)^{3/8}\). The condition on length follows, for example, from \(L(\tau)\ge L(s)-\sqrt{2 E(s)h\Delta}\), by integrating \(L'=\int kF\,ds\).

At each time reparametrize the interval around the same material label by signed arclength \(z\in[-r,r]\), with \(z=0\) at \(p\), and call its position \(Y(\tau,z)\). Periodic extension fixes the choice at a material seam. Let \(A=(2r)^{-1}\int_{-r}^rY\,dz\). Two integrations by parts on each half give
\[
 A-Y(\tau,0)=\int_{-r}^{r}{(r-|z|)^2\over4r}\,Y_{zz}\,dz .
\]
The two linear tangent terms cancel at \(z=0\). The squared \(L^2\) norm of the kernel is \(r^3/40\), and \(Y_{zz}=kN\), so \(|A-Y(\tau,0)|\le\sqrt{E(\tau)r^3/20}\). Lean verifies the one-sided integration identity for arbitrary jets and the exact squared-weight integral. [CenteredArcMotion.lean](../../Migration/CenteredArcMotion.lean)

Since \(ds_\tau=kF\,ds\), the velocity at fixed signed arclength is
\[
 Y_\tau(\tau,z)=-FN(\tau,z)-T(\tau,z)\int_0^z kF(\tau,\xi)\,d\xi .
\]
This follows by differentiating the arclength measured from \(p\) at fixed material label and differentiating the inverse parameter to keep \(z\) fixed. The mean of the normal term has magnitude at most \(\sqrt{D/(2r)}\). Integrating the absolute value of the second term in the two triangles \(0<\xi<z<r\) and \(-r<z<\xi<0\) gives at most
\[
 (2r)^{-1}\int_{-r}^r(r-|\xi|)|kF|\,d\xi\le\tfrac12\sqrt{2ED}.
\]
The restriction \(2r\le L\) keeps both estimates within one period. Integrate the resulting speed bound for \(A\) in time and add the two endpoint approximation errors to prove (1).

## A common disk for the concrete positive numerical candidate

For the [exact input](../PositiveNumericalCandidate/free_zero3.curve.json) the entire family of actual convex hulls for physical times \(0\le t\le 7/50000000\) contains the **same closed disk** about \((517/125,-1/20)\) of radius \(1567884003/200000000000>0.0078\). Consequently no pair of times in that initial interval can exhibit entire-curve migration in any direction. The later time near 23.7 used for the numerical candidate is outside this enclosure. [Certificate](clock.json) · [Numerical candidate and remaining error](../PositiveNumericalCandidate/README.md)

For the initial curve write \(X_u=a\,v,\ a=8\), with the exact trigonometric polynomial \(v\) in the input. Exact Fourier convolution gives \(|v|^2\ge d>0\) at every label, with \(d\le1\). Parseval's formula and \(\det(v,v')^2\le |v|^2|v'|^2\) bound \(E(0)\le (2a d^2)^{-1}\int |v'|^2\,du\le725.59\). The weaker denominator \(d^2\le d^{3/2}\) avoids a square root. Also \(L(0)>6ad\). Eight rational multiples of \(2\pi\) give a polygon contained in the initial convex hull. Outward-rounded Arb evaluation proves that all nonincident vertices lie strictly to the left of each oriented edge. The specified center lies on the left of every edge at distance greater than \(7/25\). Thus the polygon contains the initial disk of that radius.

Take \(r=7/500\) and use \(\Delta\le E(0)\). The above length bound ensures \(2r\le L(\tau)\) throughout the proposed interval. Formula (1) now shows that each of those same eight material labels stays within \(54432115997/200000000000\) of its initial position. In each unit direction the largest projection among the eight is therefore at least the projection of the common center plus the remaining radius. Intersection of all supporting half-planes proves the disk inclusion. The PDE estimate and the support argument are written deductions. The eight initial coordinates use Arb, and the scalar comparisons use exact integer and rational arithmetic. To replay, place the candidate input alongside these files or supply its repository path, and run \(\texttt{python physical_clock.py ../PositiveNumericalCandidate/free_zero3.curve.json}\) with Python and python-flint. [Exact comparison](physical_clock.py) · [Initial polygon](initial_disk.py) · [Integer Fourier convolution](velocity_data.py)

