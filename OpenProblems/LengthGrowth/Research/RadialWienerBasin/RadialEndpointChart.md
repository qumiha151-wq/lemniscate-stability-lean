# Continuation of polar coordinates through a finite material time

Let \(X(t,u)\) be a smooth planar immersion at positive times, periodic in
its material parameter \(u\) with period \(P>0\). Work relative to the
chosen polar origin. Write \([z,v]=\operatorname{Im}(\overline z v)\).
Suppose a positive reference scale \(R(t)\) is continuous at a finite
time \(T>0\) and the pre-endpoint bounds
\[
 |X(t,u)|\ge R(t)/2,\qquad R(t)|X_u(t,u)|\le 8[X(t,u),X_u(t,u)]
\]
hold for each label near \(T\) from below. The left neighborhood may
depend on the label. Assume that at times arbitrarily close to \(T\)
from below the immersion has a smooth angular lift with fixed drift
\(A>0\) per material period. For an \(m\)-fold polar parametrization,
\(A=2\pi m\).

There is an open time neighborhood of \(T\) with a smooth increasing
angular coordinate, a jointly smooth spatial inverse \(u=g(t,y)\) and a
positive smooth \(A\)-periodic radius \(r(t,y)\) satisfying
\[
 X(t,g(t,y))=r(t,y)e^{iy},\qquad g(t,y+A)=g(t,y)+P.
\]
The Lean entry point on a genuine forward immersion is
LengthGrowth.RadialWiener.forward_chart_across_endpoint.

The height and slope bound \(|r-1|+|r_y|\le1/2\) for the normalized polar
profile gives both pre-endpoint inequalities directly in material labels.
Indeed, with \(b=\theta_u\ge0\), the signed area density is
\(R^2 b r^2\), while \(|X_u|\le2Rb\). Continuity at \(T\) and
\(X_u(T,u)\ne0\) give strict positivity of the radius and signed area
density at every endpoint label. Compactness of a material period gives
an open time neighborhood on which all labels simultaneously retain
positive signed area density and
\(|X(t,u)-X(s,u)|<|X(s,u)|\) for every pair of times \(s,t\) there.

Choose an earlier lift \(\phi\) at one of these times \(s\). The formula
\[
 \theta(t,u)=\phi(u)+\arg\bigl(X(t,u)/X(s,u)\bigr)
\]
retains the original drift and is smooth because the ratio has positive
real part. Differentiating \(X=|X|e^{i\theta}\) gives
\([X,X_u]=|X|^2\theta_u>0\). The positive drift and continuity make
the increasing lift surjective. Its slice inverse varies smoothly with
time by the inverse function theorem for \((t,u)\mapsto(t,\theta(t,u))\).

This result supplies the coordinate extension once the material lower
bounds hold. Applying the finite-interval Fourier trapping estimate to
the initial material chart and identifying the physical length under
the resulting moving relabeling are further steps in the initial-data
length theorem.
