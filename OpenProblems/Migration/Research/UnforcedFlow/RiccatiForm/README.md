# A spectral test for the true curvature tube

On the periodic coordinate measured in units of the Riccati length scale, write $k,w,j$ for the reference curvature and its first two derivatives. For a variation $z$, periodic integration by parts gives its energy quadratic form
$$
 Q(z)=\int\left[-(z'')^2+\tfrac52 k^2(z')^2-
           (3w^2+\tfrac72kj+\tfrac54 k^4)z^2\right].
$$
For periodic differentiable witness functions $c,b,a$, define
$$
 h_0=1+3w^2+\tfrac72kj+\tfrac54k^4+c'-b^2,\quad
 h_1=-\tfrac52k^2+a'+2b-a^2,\quad r=b'+c-ba.
$$
Adding the integral of the derivative of $cz^2+2bzz'+a(z')^2$ gives the identity
$$
 \int z^2-Q(z)=\int\big[(z''+bz+az')^2+h_0z^2+2rzz'+h_1(z')^2\big].
$$
If $h_0,h_1\ge m+|r|$ at every point, then
$Q(z)+m\int(z^2+(z')^2)\le\int z^2$.
This holds for every periodic smooth variation. [Lean square completion](../../../Migration/RiccatiSpectralBound.lean)

For the perturbation, integrate the $kj$ term by parts to obtain the reference quadratic form using only $k,w$, including its mixed $7kwzz'$ term. Let $K,W$ denote the two corresponding components of a trial curve. If the changes in each of the two diagonal coefficients plus half the absolute change in the mixed coefficient are at most $m$, the bound $\int z^2$ also holds for the trial form. The Lean theorem derives this implication from the reference derivatives, the periodic traces and the three witness fields. It permits arbitrary smooth $z$. [Trial-form comparison](../../../Migration/RiccatiCurvatureTube.lean)

## The 454 concrete comparisons

On each time interval write $V,B$ for upper bounds on $|k|,|w|$ and $d,e$ for upper bounds on $|K-k|,|W-w|$. Put $X=\tfrac72(Ve+(B+e)d)$. The following two tests suffice.
$$
 \tfrac12(2B+e)e+5(V+d)^3d+X<m,\qquad
 \tfrac52(2V+d)d+X<m .
$$
The inequalities for the squares, fourth powers and products of the real-valued fields are proved in Lean. For each of the 454 time intervals the generator rounds $V,B,d,e$ upwards and the available margin $m$ downwards on the grid of denominator $2^{48}$. It covers the decimal and binary64 interpretations of every input field. The Lean kernel verifies every pair of strict integer inequalities, their conversion to real inequalities, and the coefficient bound for all rows. [Real-valued perturbations](../../../Migration/RiccatiTubeLoss.lean) · [Exact integer conversion](../../../Migration/RiccatiIntegerRows.lean) · [All 454 rows](../../../Migration/RiccatiCertifiedRows.lean)

The spatial bounds on the Fourier fields and the pointwise witness margins come from the separate continuum computations in the free-flow proof. The results here verify the square completion and the effect of the measured curvature perturbations. [Free comparison](../UnforcedTube.md) · [Kernel receipt](Verification.json)

Run these commands from the Migration project. The first reads the archived copies of the two original JSON traces included here. To use the JSON files from a frozen rebuild, also pass the option --inputs PATH.

~~~sh
python Research/UnforcedFlow/RiccatiForm/generate_rows.py --output Migration/RiccatiCertifiedRows.lean --check
lake build Migration.RiccatiCertifiedRows
~~~
