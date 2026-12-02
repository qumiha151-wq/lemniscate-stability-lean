# The disk limit at fixed winding

Fix a nonzero integer \(p\). Take positive integers \(q\to\infty\) with \(\gcd(|p|,q)=1\), and set \(\delta=p\pi/q\). Normalize the center to zero and the homothetic expansion coefficient to one. Let \(C_q\) be the primitive closed immersed expander obtained by reflection of the returning arc in [the two-sided branch through Bernoulli](../ZeroAngleBranch/ZeroAngleBranch.md). The arguments below use that branch's outward-rounded shooting certificate. They are written proofs.

Put \(d=(15/2)^{1/4}\) and \(K=\int_0^1(1-x^4)^{-1/2}\,dx\). The compact images \(C_q\) converge in Hausdorff distance to the closed disk of radius \(d\), with error \(O_p(q^{-1})\). Their arclengths at time zero satisfy

\[
  \lim_{q\to\infty}\frac{\operatorname{Length}(C_q)}{q}=4dK .
\]

The arclength measures divided by the total lengths converge weakly to a rotation-invariant probability measure on the disk. Under that measure the angle is uniform, independent of the radius \(R\), and \(R/d\) has density \(1/(K\sqrt{1-x^4})\) on \(0<x<1\).

## Reduction to the limiting half-arc

Let \(H_\delta(t)\), \(0\le t\le1\), denote the physical first arc parametrized with constant speed \(\ell_\delta\), its arclength. The shooting root, including its duration, depends real analytically on \(\delta\) near zero. The polynomial support ODE and its reconstruction in the plane have smooth dependence on initial data and time on a neighborhood of this compact segment. Initial frames can be chosen identically. After restricting to a smaller angle interval, the derivative \(\partial_\delta H_\delta(t)\) is uniformly bounded there for \(0\le t\le 1\). In particular

\[
 \sup_{t\in[0,1]} |H_\delta(t)-H_0(t)|\le M|\delta|,
 \qquad |\ell_\delta-\ell_0|\le M|\delta|
\]

for one finite \(M\). At zero the true half-arc is the Bernoulli arc and \(\ell_0=2dK\). For its curvature \(k\) the two support components are \(P=-5k^3/18,\ Q=5kk'/6\), and \(k'^2=9/d^4-k^4/9\). Consequently

\[
 |H_0|^2=P^2+Q^2=\frac{25}{4d^4}k^2 .
\]

Writing \(k(s)=3w(s/d)/d\) gives \(|H_0(s/\ell_0)|=d|w(s/d)|\). On this arc \(w\) decreases from \(1\) to \(-1\) and \(w'^2=1-w^4\). The range of the radial function is exactly \([0,d]\).

## Angular approximation and lengths

The two seam reflections generate a rotation through \(2p\pi/q\). Coprimality makes its powers all \(q\) equally spaced rotations. The full image is the union of the \(q\) rotated copies of \(H_\delta\) and of \(q\) rotated copies of its reflection. Every point of the image has norm at most \(d+M|\delta|\). Conversely, for \(z\) in the disk, choose \(t\) with \(|H_0(t)|=|z|\). Some grid rotation takes \(H_0(t)\) within distance \(\pi d/q\) of \(z\), by the chord bound, including \(z=0\). Applying that same rotation to \(H_\delta(t)\) gives a point of the actual image within \(\pi d/q+M|\delta|\) of \(z\). This proves the Hausdorff estimate. The primitive length is exactly \(2q\ell_\delta\), proving the stated limit.

At time \(t\ge0\) the length is \(2q\ell_\delta(1+4t)^{1/4}\). It follows that even at a prescribed nonzero turning number, the asymptotic ratio of length to \(t^{1/4}\) has no common finite upper bound over the primitive members of this family. Each member individually has a finite ratio.

## Normalized arclength

For a Lipschitz function \(f\) on a disk containing all the images, integrate \(f\) against the normalized arclength of \(C_q\). This is the average over the \(2q\) arcs of the integral over \(0\le t\le1\) of \(f\) at the rotated or reflected \(H_\delta(t)\). Replacing \(H_\delta\) by \(H_0\) changes the average by at most \(M|\delta|\operatorname{Lip}(f)\). For each \(t\), replacing the \(q\) grid angles by uniform angular measure costs at most \(\pi d\operatorname{Lip}(f)/q\) by partition into equal angular sectors. The angular integrals depend only on radius, so the reflected copy contributes the same quantity. This proves convergence for Lipschitz functions and, by uniform approximation on the common compact disk, for all continuous functions.

Finally, under uniform arclength on the Bernoulli half-arc, the variable \(w\) traverses \([1,-1]\) once. The change of variable \(ds=d\,|dw|/\sqrt{1-w^4}\) and \(\ell_0=2dK\) give the asserted density for \(|w|=R/d\). The limiting measure and limiting compact image are independent of the fixed nonzero integer \(p\).
