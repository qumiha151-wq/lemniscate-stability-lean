# A closed convex elastic flow must more than triple its area to migrate

Let \(X(t)\) be a smooth closed planar free elastic flow on \([s,t]\). Suppose each intermediate image is the positively oriented simple boundary of a convex region \(\Omega_v\). Weakly positive signed curvature suffices. If a line strictly separates the two endpoint images, then their ordinary enclosed areas obey
\[
                   |\Omega_t|>\tfrac{10}{3}|\Omega_s|.                 \tag{1}
\]
There is no smallness requirement on the bending energy, no assumption on the time elapsed, and no similarity assumption. The proof uses a monotonicity law for every affine function \(f(x)=a+b\cdot x\):
\[
 \frac{d}{dv}\int_{\Omega_v} f(x)^2\,dx
       =\frac12\int_{X(v)}k\,[k f(X)-2b\cdot n]^2\,ds\ \ge 0,        \tag{2}
\]
where \(n\) is the exterior unit normal. For general oriented immersed closed flows, (2) is an equality for signed winding area, with the factor \(k\) retaining its sign. Positivity in (2) uses nonnegative curvature throughout the comparison.

## First variation and the finite-time moment matrix

Use arclength, left normal \(N=JT=-n\), \(T_s=kN\), and \(F=k_{ss}+k^3/2\). The material velocity is \(-FN\), so the outward speed on a positively oriented Jordan boundary is \(F\). Set \(h=f(X),\ q=b\cdot T,\ z=b\cdot N\). Thus \(h_s=q,\ q_s=kz,\ z_s=-kq\). Direct differentiation gives the identity on the actual curve
\[
 Fh^2-\tfrac12 k(kh+2z)^2=(k_s h^2-2khq-2qz)_s .
\]
The derivative on the right integrates to zero around the period. The variation of the domain integral on the left of (2) is \(\int_{\partial\Omega}Fh^2ds\). For an immersion the same formula follows by differentiating its signed Green integral. For example, after rotating to coordinates \((x,y)\), the Green integral for \(f=y+a\) is \(-\oint(y+a)^3dx/3\). This gives the ordinary domain moment for positive Jordan orientation and counts winding elsewhere. Arbitrary \(b\) follow by scaling the direction. The case of a constant \(f\) gives \(A'=\tfrac12\int k^3ds>0\) on a smooth convex closed curve.

Let \(A=|\Omega|\), \(C=A^{-1}\int_{\Omega}x\,dx\), and let \(\Sigma\) be the covariance matrix of the uniform distribution in \(\Omega\). Equation (2) says that \(\int_{\Omega}(1,x)(1,x)^{\mathsf T}dx\) increases in the positive semidefinite order. In particular, after projecting onto a line, let \(x_0,x_1\) be the two projected area centroids and \(\sigma_0^2,\sigma_1^2\) the projected variances. Write \(r=A_1/A_0>1\). Optimizing the difference of the two projected square moments over the additive constant yields
\[
       r(x_1-x_0)^2\ \le\ (r-1)(r\sigma_1^2-\sigma_0^2).             \tag{3}
\]
Indeed use the offset \((r x_1-x_0)/(r-1)\) as the center of the square. In particular \(\Sigma_0\le r\Sigma_1\). Positive semidefinite ordering of the homogeneous moment matrices is preserved under every simultaneous invertible affine change of the endpoint regions, by change of variables and congruence. The affine changes below only compare endpoint measures.

## Distances from supporting lines of any convex region

Let \(y\) be distance to a supporting line for a bounded convex region with nonempty interior, and let its range be \([0,w]\). For the uniform area law, \(\mathbb E[y]\ge\sqrt{2}\,\sigma_y\), at either supporting line. Here is a two-dimensional proof. The horizontal section length is a nonnegative concave density on \([0,w]\), by taking convex combinations of sections. A nonnegative piecewise-linear concave density is a positive mixture of triangular tents whose bases are the same interval: retain the linear interpolation between the endpoint values, and use a tent at each interior break with coefficient equal to its downward slope jump divided by the slope jump of the unit tent. The two endpoint affine terms are themselves tents with an endpoint apex. Normalizing gives a probability mixture. Approximation by linear interpolation and dominated convergence establish the same inequalities for any concave section density. Values at the two endpoints do not affect the integrals.

For a normalized tent with apex \(z\in[0,w]\), the first two moments are \((w+z)/3\) and \((w^2+wz+z^2)/6\), by integration on the two affine pieces. If \(b,d\) are the mean apex and the mean squared apex in the mixture, then \(b^2\le d\le wb\). The displayed moment formulas give \(2\operatorname{Var}(y)\le\mathbb E[y]^2\) and \(\operatorname{Var}(y)\ge w^2/24\). In particular a planar convex region with centroid zero and covariance equal to the identity contains the disk of radius \(\sqrt2\), by the supporting-half-plane characterization of a convex body.

For a strictly separated pair, orient the projected coordinate from the earlier toward the terminal body. The centroid gap \(d_*=x_1-x_0\) is strictly larger than the sum of the two margins. Thus \(d_*>\sqrt2(\sigma_0+\sigma_1)\). Applying (3), and writing \(x=\sigma_0/\sigma_1>0\), gives
\[
                    2r(1+x)^2 < (r-1)(r-x^2).                        \tag{4}
\]
This already proves \(r>3\).

## The second planar direction

Apply a common affine change so the terminal covariance becomes the identity and rotate so the separating normal is vertical. Its area \(A_1\) in these coordinates is at least \(2\pi\) by the disk inclusion. The vertical standard deviation of the initial body is \(x\), and its horizontal variance is at most \(r\) by (3). Therefore \(\sqrt{\det\Sigma_0}\le\sqrt r\,x\).

For every plane region of area \(A\) with positive covariance, \(A\le4\pi\sqrt{\det\Sigma}\). Indeed after independently normalizing its covariance to the identity and subtracting its centroid, its polar second moment is \(2A'\), where \(A'=A/\sqrt{\det\Sigma}\). The centered disk of area \(A'\) minimizes the polar moment among all regions of that area: mass outside the disk costs at least the squared radius times its area, and the same amount removed from the disk saves at most that amount. Its polar moment is \(A'^2/(2\pi)\), yielding \(A'\le4\pi\). Consequently
\[
        \frac{2\pi}{r}\le A_0\le4\pi\sqrt r\,x,\qquad
                         1\le4r^3x^2 .                                \tag{5}
\]
If \(r\le10/3\), (5) gives \(x>2/25\). But (4) yields
\[
       r-3>4x+(3-1/r)x^2
            >\frac8{25}+\frac83\left(\frac2{25}\right)^2>\frac13
\]
because \(r>3\). This contradicts \(r\le10/3\), proving (1).

## Where the criterion applies

Writing \(E=\tfrac12\int k^2ds\), the convex-flow inequality \((A E^2)'\le0\) gives a time-independent energy cost as well. A separated pair must have \(E(t)<\sqrt{3/10}\,E(s)\). Thus it must lose more than 45 percent of the earlier bending energy, however long the time interval lasts. [Convex area and bending energy](../../../LengthGrowth/Research/ConvexFreeElasticFlow.tex)

The moment ordering can hold on every subinterval of a continuous migrating path of convex domains. Consider disks with radii \(R\ge1\) and centers \(c_R=\alpha(R-1)e\) for a fixed unit vector \(e\) and \(1<\alpha<\sqrt2\). Their covariance is \(R^2 I/4\). For \(b\in\mathbb R^2\), put \(u=a+b\cdot c_R\). Dividing the derivative of the affine-square area moment by \(\pi R\) gives
\[
   2u^2+2\alpha R(b\cdot e)u+R^2|b|^2
   =2\big(u+\alpha R(b\cdot e)/2\big)^2+
        R^2\big(|b|^2-\alpha^2(b\cdot e)^2/2\big)\ge0 .
\]
Yet the disks are strictly separated from the initial disk once \(R>(\alpha+1)/(\alpha-1)\). These moving disks test the cumulative ordering even for smooth convex domains. The free elastic velocity of a circle has zero translational component, so this path is not an elastic flow.

Nor can one simply truncate at the separating level. For a regular horizontal cut and \(h=X\cdot e-c,\ q=e\cdot T,\ z=e\cdot N\), the derivative of \(\int_{\Omega}(h_+)^2\) is \(\tfrac12\int_{h>0} k(kh+2z)^2ds+2\int_{h>0}k(q^2-z^2)ds\). The last term is the boundary correction. For a genuine strictly convex counterexample to monotonicity at an arbitrary level, prescribe the radius of curvature \(r(\theta)=1-\delta\cos(2\theta)\) with \(\delta=1/4\), using \(\theta=0\) for the upward exterior normal. The radius is positive and its first harmonics vanish, so integrating \(X_\theta=rT\) gives a smooth closed strictly convex curve. At its highest point,
\[
        F=\frac{(1-\delta)/2-4\delta}{(1-\delta)^4}<0 .
\]
This follows from \(k=1/r,\ F=k(k k_\theta)_\theta+k^3/2\). The cap above a level just below this point lies in an open arc where \(F<0\). The transport formula gives a strictly negative initial derivative of the truncated moment on the true smooth flow. This example starts with an intersecting line. It does not exhibit complete migration.

For an arbitrary smooth interval with positively oriented convex *endpoints* but possibly nonconvex intermediate immersions, failure of (3) gives a quantitative necessary negative-curvature contribution. For each fixed affine \(f\),
\[
 \frac12\int_s^t\int_{k<0}|k|(kf+2b\cdot N)^2\,ds\,dv
 \ \ge\ \int_{\Omega_s}f^2-\int_{\Omega_t}f^2 .
\]
The right side can be optimized over the constant in \(f\). This follows by integrating the signed identity and dropping its nonnegative part. It explains why endpoint convexity alone does not imply (1). The unrestricted closed-flow separation question remains open.

Lean checks the periodic spatial primitive, the time derivative of the actual material-coordinate Green moment, and monotonicity on nonnegative-curvature slabs. It also checks the tent-mixture variance inequalities, optimization over affine offsets and the scalar \(10/3\) contradiction. Identification with ordinary domain area by Green's theorem, the reduction of general convex sections to tents and the planar covariance normalization use the mathematical arguments above. [Spatial force identity](../../Migration/AffineAreaSquare.lean) · [Physical moment and monotonicity](../../Migration/PhysicalAffineArea.lean) · [Convex moment estimates](../../Migration/ConvexAreaGap.lean)
