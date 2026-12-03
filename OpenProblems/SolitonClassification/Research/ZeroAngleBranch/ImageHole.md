# The central hole in the full image

Let \(C_\theta\) be the complete physical image obtained from the returning branch through Bernoulli. Let \(D\) be the closed disk centered at the origin with radius \(d=(15/2)^{1/4}\). As \(\theta\to0\) through nonzero angles, the distance from the expansion center to \(C_\theta\) satisfies

\[
 \frac{\operatorname{dist}(0,C_\theta)}{|\theta|}\longrightarrow c,
 \qquad \frac13<c<\frac12.
\]

The theorem `full_image_hole` includes irrational as well as rational seam ratios. The function \(s(\theta)\) from the [local crossing calculation](RadialResponse.md) gives the unique minimizer on the initial half-arc for all sufficiently small \(|\theta|\). Compactness forces every minimizer into the neighborhood of the Bernoulli crossing, where the implicit equation \(Q=0\) has this unique solution. Rotations and reflections preserve radius, so the attained minimum on the half-arc equals the distance to the entire image.

For fixed nonzero signed tangent winding \(p\), take \(\theta=p\pi/q\). For all sufficiently large positive denominators \(q\) coprime to \(|p|\), Lean proves

\[
 \frac{|p|\pi}{3q}\le d_{\mathrm H}(C_{p\pi/q},D)
 \le \frac{2(e^{85}+75)|p|\pi+\pi d}{q}.
\]

The lower bound uses the origin as a point in the disk and the attained inner radius as its distance to the image. The upper bound comes from the [disk approximation theorem](../BernoulliDiskLimit/KernelResults.md). The theorem `fixed_winding_disk_two_sided` establishes the exact order in \(q\).
