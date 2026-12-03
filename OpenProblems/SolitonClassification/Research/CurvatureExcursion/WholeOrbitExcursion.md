# A universal signed-curvature excursion for closed similarity profiles

Normalize the dilation coefficient to one. Every noncircular smooth closed planar similarity expander attains both
\[
 k>\frac{751}{1000}\,2^{1/4},\qquad k<-\frac{751}{1000}\,2^{1/4}.
\]
The same conclusion holds for a noncircular profile defined on the whole arclength line whose image is bounded. The numerical threshold is independent of the radius, the maximum curvature, the rotation coefficient, the winding and the period. A forward orbit with bounded image which stays in either corresponding half-space converges in support coordinates to the circle of that sign.

## The support identity

Write \(P=X\cdot N,\ Q=X\cdot T,\ v=k',\ F=k''+k^3/2=-P-bQ\), where \(b\) is the rotation coefficient. Then \(P'=-kQ,\ Q'=1+kP\). Set \(S=k'N+k^2T/2\), so \(S'=FN\). Rotation through \(+\pi/2\) is denoted by \(i\). The following three scalar primitives work for any real \(b\):
\[
 \begin{aligned}
 U&=-S\cdot(X+biX)+bk, &U'&=F^2-k^2/2,\\
 W&=-Q+bP, &W'&=kF-1,\\
 v'&=F-k^3/2 .
 \end{aligned}
\]
Choose either \(c=2^{1/4}\) or \(c=-2^{1/4}\). Put \(\alpha=c^2=\sqrt 2,\ x=k/c,\ y=cF,\ H(x)=x^3-(x+1)/2\), and
\[
 e=y-(x+1)/2=\alpha x''+H(x),\qquad G=c^2 U-W-cv .
\]
Direct expansion using \(c^4=2\) gives
\[
 G'=y^2-x^2-(xy-1)-(y-x^3)
    =e^2+(x-1)^2(x+3/4).
\]
Write \(r_+=\max(r,0)\) and \(A=e^2+(x-1)^2(x+3/4)_+\).

## A quantitative local estimate

Assume \(x\ge-751/1000\). At every \(s\) with \(x(s)<-3/4\) the following bound holds:
\[
 \int_{s-1}^{s+1} A(t)\,dt>1/125 .
\]
To prove it, translate \(s\) to zero and suppose the integral were at most \(1/125\). Then \(\|e\|_{L^2(-1,1)}<9/100\). For \(x\ge-1\), the factorization \(1+H(x)=(x+1)((x-1/2)^2+1/4)\) gives \(-H(x)\le1\). Taylor's formula with integral remainder and Cauchy–Schwarz therefore give, for either sign and \(0\le t\le1\),
\[
 x(\pm t)\le x(0)\pm t x'(0)+\frac{t^2}{2\alpha}
        +\frac{9t^{3/2}}{100\alpha\sqrt3}.
\]
At \(h=1/16\), the lower bound \(x(\pm h)\ge-751/1000\) and \(x(0)<-3/4\) imply
\[
 |x'(0)|\le\frac1{1000h}+\frac h{2\alpha}+\frac{9\sqrt h}{100\alpha\sqrt3}<\frac6{125}.
\]
Here \(7/5<\alpha<3/2\) and \(1/\sqrt3<3/5\). For \(|t|\le l=7/10\), use \(t^{3/2}\le t\) for nonnegative \(t\) in the same Taylor bound to get \(x(t)\le-1/2\). On this interval \(H(x)\le-3/8\), since \(H(-1/2)=-3/8\) and \(H\) is increasing for \(x\le-1/2\). Also
\[
 |x+3/4|\le \tfrac49(x-1)^2(x+3/4)_+ +1/1000 .
\]
Test \(\alpha x''=e-H(x)\) against \(\phi(t)=(1-t^2/l^2)^2\) on \([-l,l]\). Both \(\phi\) and \(\phi'\) vanish at the endpoints, \(0\le\phi\le1,\ \int\phi=16l/15,\ |\phi''|\le8/l^2\). Two integrations by parts allow replacement of \(\int\phi x''\) by \(\int\phi''(x+3/4)\). Cauchy–Schwarz and the previous inequalities imply
\[
 \frac{3}{8}\frac{16l}{15}\le
 \sqrt{\frac{2l}{125}}+\frac{8\alpha}{l^2}
        \left(\frac{4}{9\cdot125}+\frac{2l}{1000}\right)
 <\frac{3}{25}+\frac{12}{l^2}
        \left(\frac{4}{9\cdot125}+\frac{2l}{1000}\right)<\frac{7}{25}.
\]
The left side equals \(7/25\), a contradiction.

## A monotone quantity for the complete orbit

The negative part of \((x-1)^2(x+3/4)\) is at most \((1751/1000)^2/1000<2/625\) where \(x<-3/4\), and vanishes elsewhere. The local estimate gives \(G'\ge A-\frac25\int_{s-1}^{s+1}A\) for every \(s\). Define the bounded correction on a bounded orbit by
\[
 D(s)=\tfrac12\int_{-1}^1\int_s^{s+t}A(v)\,dv\,dt .
\]
The inner integral is oriented. Thus \(D'=\frac12\int_{s-1}^{s+1}A-A(s)\), and
\[
             (G+\tfrac45D)'\ \ge\ \tfrac15 A(s)\ \ge 0 .
\]
For a periodic profile, integrate over one period. This forces \(A=0\) throughout. The local estimate excludes \(x<-3/4\), and the remaining zero set of the nonnegative potential is \(x\in\{-3/4,1\}\). Continuity makes \(x\) constant. The value \(-3/4\) is impossible since \(H(-3/4)=-35/64\) and \(e=0\). Thus \(k=c,\ v=0,\ F=1/c\). From \(P+bQ=-1/c\) and its derivative \(0=-cQ+b(1+cP)\) one obtains \(Q=0,\ P=-1/c\), the centered circle.

For a two-sided complete orbit with bounded \(X,k\), the equation bounds \(k''\), hence \(k'\) by a unit-interval difference quotient with its Taylor remainder. The orbit closure in \((k,v,P,Q)\) is compact and invariant under the smooth polynomial support system. On this closure \(G+4D/5\) is a continuous function of the state, since the correction uses only flow over a compact interval of radius one. Take a maximizing state and follow its forward orbit. Monotonicity forces \(A=0\) there. After time one, the full centered windows lie on that orbit, so the same zero-set argument forces the centered circle. Uniqueness of the support system identifies the maximizing state with that equilibrium. Applying the argument backward at a minimizing state gives the same equilibrium for the chosen \(c\). The corrected quantity is therefore constant over the closure and the whole orbit is the circle. For a forward bounded orbit, use the compact omega-limit set; the corrected quantity is constant on it since its time limit exists, and the same argument identifies its only state. Apply the conclusions for the two signs of \(c\) to obtain both strict excursions in the statement.

Bounded image supplies the curvature bound used here. If \(|X|\le R\), take \(B=(1+|b|)R>0\), so \(|S'|=|F|\le B\). At a point where \(w=|S|>0\), follow the solution over an interval of length \(w/(4B)\); throughout, \(3w/4\le|S|\le5w/4\). Integrating \((X\cdot S)'=k^2/2+PF\) gives an interval average \(\overline{k^2}\le C R B\), with an absolute constant. Also \((kv)'=|S|^2-3k^4/4+kF\), while \(k^2\le5w/2\) and \(|v|\le5w/4\). Its averaged endpoint term is bounded by \(C B\sqrt w\) and \(\overline{k^4}\le (5w/2)\overline{k^2}\). Hence \(w^2\le C(B\sqrt w+RBw)\), which bounds \(w\) and then \(|k|\) uniformly from \(B,R\). All intervals used start at the given point and extend forward. [Detailed stress estimate](../RadiusBounds/UniformRadiusGapAllPitches.md)

## Independent local estimate using only rational comparisons

The Lean argument for the same local bound uses elementary Taylor estimates in place of the quartic cutoff. For any interval \([a,b]\) within the test window, if \(X''\le B+C A\) there and \(C\ge0\), the upper Taylor remainder based at either endpoint is at most \(B(b-a)^2/2+C(b-a)/125\). This follows by integrating the upper bound on \(X''\) first between two arbitrary points and then from an endpoint of the interval.

First use \(X=\alpha x,\ B=11/10,\ C=5/2\), by \(e\le(5/2)e^2+1/10\). At distance \(1/16\) this gives \(|\alpha x'(s)|\le79/1000\). Out to distance \(7/10\) it gives \(x\le-1/2\). There one may use \(X=-\alpha x,\ B=-13/40,\ C=5\), since \(H\le-3/8\) and \(-e\le5e^2+1/20\). For each \(1/2\le t\le7/10\), add the forward and backward Taylor estimates to obtain
\[
 x(s+t)+x(s-t)+3/2\ge1/40 .
\]
Also \(x+3/4\le 4A/9\) throughout this part of the window. Integration over \(t\) now gives \(1/200\le 4/(9\cdot125)\), which is false. The two folded intervals have disjoint interiors and are charged against one full-window integral.

## Verification

The theorem \(\mathtt{closed\_signed\_excursions}\) proves both strict inequalities for any noncircular positive-period solution of the actual support equations. It derives the normalized scalar equation from those equations and uses the kernel-verified local estimate. The sign of \(b\) and the period are unrestricted. The complete nonperiodic \(751/1000\) statement and the one-sided convergence assertion have the mathematical proofs above. [Periodic Lean theorem](../../SolitonClassification/ExcursionPeriodic.lean) · [Full local estimate](../../SolitonClassification/ExcursionLocal.lean) · [Kernel verification](Verification.json)
