# Geometry at the bottom of the noncircular similarity spectrum

Let \(U=L\int k^2\,ds\). Every least-energy noncircular closed free-elastic similarity profile has one transverse double point, turning number zero and \(U\le 36\pi\). The following estimates apply to **every** smooth closed zero-turn immersion under this cap. In particular they allow an arbitrary rotation rate in the similarity generator. [Least-profile existence and energy](OneTurnThreshold.md) · [Single-crossing theorem](SingleCrossing.md)

* The angle \(\beta\in(0,\pi)\) between the two oriented tangents at the crossing satisfies \(1.50<\beta<1.93\) radians. Reversing the orientation of the whole immersion preserves this angle.
* Divide the parameter circle at a minimum and a maximum of its real tangent angle. On the arc from minimum to maximum the preferred curvature sign is positive, and on the other arc it is negative. Less than \(0.59\%\) of the total squared curvature lies where the sign disagrees with this prescription. The cuts here are angular extrema and can differ from the two crossing visits.
* Its group of rotations preserving the image has order at most two. In the order-two case the rotation center is the double point, its preimages are half a period apart, and both are inflections. For a pure homothetic expander these two inflections are simple.

## Signed curvature on the two angular excursions

Use \(t=s/L\in[0,1]\), write \(K=Lk\), and choose a continuous periodic tangent angle \(\theta\). Subtract the midpoint of the range so the minimum and maximum are \(-a,a\). Start at a minimum and fix a point attaining the maximum. Let \(d=1\) until this maximum and \(d=-1\) for the rest of the traversal. Closure gives \(\int_0^1\cos\theta\,dt=0\), hence \(a>\pi/2\). The two passages across the range give \(4a\le\int_0^1|K|\,dt\le\sqrt{U}\), hence \(a<\pi\). Define

\[
w(u)=\sqrt{\cos u-\cos a},\qquad I(a)=\int_0^a w(u)\,du,\qquad C=4I(a)/(-\cos a).
\]

The fundamental theorem applied to a primitive of \(w\) along each arc gives \(\int dKw(\theta)\,dt=4I(a)\), including curves whose angle reverses direction within either arc. Closure gives \(\int w(\theta)^2\,dt=-\cos a\). Expanding the square therefore gives the exact remainder

\[
\int_0^1(K-dCw(\theta))^2\,dt
=U-\frac{16I(a)^2}{-\cos a}\le U-B_8,
\]

where \(B_8\) is the normalized bending of the once-covered Euler figure-eight elastica. The last bound uses the exact minimum of the scalar calibration. Wherever \(dK<0\), the integrand is at least \(K^2\). The error fraction is at most \(1-B_8/U\le 1-B_8/(36\pi)<0.0059\), using \(B_8>112.43960\). [Scalar minimization and certified enclosure](ZeroTurnCalibration.md) · [Published half-fold minimizer](https://doi.org/10.1007/s00526-023-02559-7)

In Lean the input is the physical closed Frenet curve, its zero total curvature and the energy cap. The verified scalar lower bound \(112\) proves a relative squared error below \(1\%\). The sharper number above uses the written enclosure for \(B_8\). [Exact integral identity](../../SolitonClassification/SignedAngleDefect.lean) · [Physical curvature approximation](../../SolitonClassification/LeastBendingGeometry.lean) · [Curvature with the opposite sign](../../SolitonClassification/OpposedBending.lean)

## Crossing angle

The [two supporting lines argument](../BernoulliComparison/CrossingWindow.md) now gives the sharper bounds $1.504<\beta<1.922$ without the grid computation. The earlier argument follows.

The two returning leaves have signed turns of equal magnitude \(2\pi-\beta\) because each is a Jordan loop with a convex corner and their orientations are opposite. Denote their lengths and bending energies by \(L_i,B_i\). Since \(\sqrt{L_1B_1}+\sqrt{L_2B_2}\le\sqrt U\), one leaf has \(L_iB_i\le 9\pi\). Use this leaf, rescaled to length one, and write \(E=L_iB_i\), \(\sigma=\pi-\beta/2\). Rotate its real tangent angle so its range is \([-a,a]\). Its endpoint angles differ by \(2\sigma\), so \(\sigma\le a\). Again closure gives \(a>\pi/2\); a single passage across the range gives \(2a\le\sqrt E<5.34\).

For any continuous nonnegative even weight \(w\) decreasing on \([0,a]\), take a primitive \(H\). The variation of \(H(\theta)\) is at least twice its range minus the absolute difference of its endpoint values. This follows by considering the three successive portions of the arc cut at its first encounter with each extreme, in whichever order those encounters occur. Among subintervals of \([-a,a]\) of width \(2\sigma\), the integral of \(w\) is largest on \([-\sigma,\sigma]\), by evenness and monotonicity. With the same cosine weight as above this yields

\[
E\ge \frac{\left(2\int_0^a w(u)\,du+
                 2\int_\sigma^a w(u)\,du\right)^2}{-\cos a}.
\]

When \(\beta\le3/2\), one has \(a\ge\pi-3/4\) and the first integral alone suffices. When \(\beta\ge193/100\), replace the lower limit of the second integral by \(\min(a,\pi-193/200)\), which gives a lower bound for its original value. The accompanying exact-integer computation covers \(\pi/2<a<2.67\) by mesh cells of width \(1/8192\), retaining the relevant cells in each case. In each cell it bounds the numerator using the left endpoint of the parameter cell and right-endpoint lower Darboux sums in the integration variable. It bounds the denominator using the right endpoint of the parameter cell. Consecutive cosine Taylor sums through degrees 22 and 24 enclose each cosine. The terms decrease past degree two throughout this interval, and integer square roots are rounded down. The elementary bounds \(3.141592<\pi<3.141593\) are used only to select cells and compare energies. The two lower bounds are respectively \(28.277076\) and \(28.284802\), both exceeding \(9\pi\). This proves the claimed angle band. [Integer replay](crossing_angle_bounds.py)

## Symmetries and the uniqueness question

The [subsequent classification](../BernoulliComparison/LeastNoncircle.md) now resolves uniqueness at the minimum by a full-period Fourier argument. The geometric observations below describe what can be inferred before using that argument.

The unique crossing \(q\) is fixed by every rotation of the image. A rotation permutes the two leaves. A rotation preserving one leaf also preserves its bounded Jordan domain and its one-sided tangent cone at \(q\). This cone is a sector of angle strictly between zero and \(\pi\), and the only plane rotation preserving such a sector fixes both boundary rays individually and is the identity. Thus the action of the rotation group on the two leaves is faithful.

A nonidentity rotation must consequently be the half-turn about \(q\), exchanging the leaves. The transverse double point allows each image symmetry to lift to an arclength isometry of the parameter circle. Off the double point the inverse label is unique, and at each visit the smooth continuation follows the unique branch with its limiting tangent line. Since plane rotations preserve the orientation of the plane and the two leaves are traversed with opposite Jordan orientations, the lifted half-turn reverses the parameter orientation. Such an isometry has exactly two fixed labels, half a period apart. Both must map to the fixed point \(q\) in the plane. Around either fixed label \(s_0\), one has \(X(s_0+h)-q=-(X(s_0-h)-q)\). The curvature at the crossing visits vanishes.

For a similarity profile the center of this half-turn equals the center of the similarity generator. Conjugate the generator by the half-turn. Its linear part is unchanged, and both generators give the prescribed normal velocity on the same immersion. Their difference is a constant vector tangent everywhere. A nonzero such vector would force a connected regular immersion into a line and prevent periodic closure. The centers coincide because a positive dilation makes the linear part invertible. Normalize dilation to one. The support ODE is \(k'=v,\ v'=-k^3/2-P-bQ,\ P'=-kQ,\ Q'=1+kP\). At either crossing visit \(k=P=Q=0\). For \(b=0\), the additional condition \(v=0\) would give the straight-line solution \((0,0,0,s-s_0)\) by uniqueness. Thus both centered inflections are simple in the homothetic case. For arbitrary \(b\ne0\), a centered inflection with \(v=0\) has \(k''=0,\ k'''=-b\) and is cubic. Both visits cannot be cubic, since identical support initial data would give equal signed turn on the two half-period leaves.

These estimates do not force the two lobes to be reflections of each other, and they do not place the entire normalized support trajectory inside the verified Bernoulli isolation neighborhood. In particular the local isolation theorem and dynamical stability do not identify the least profile globally. The known expanding jellyfish with dihedral rotation order at least three are excluded from this energy range. The arXiv record of Andrews and Wheeler presents their infinite family as a preprint. [Local Bernoulli classification](../BernoulliReturnClassification/BernoulliLocalClassification.md) · [Andrews and Wheeler](https://arxiv.org/abs/2601.21227)
