# Local classification of all closed similarity profiles near the Bernoulli support orbit

> For the [fully formalized proof using a positive integral](../HillReturn/README.md), see the new local classification. It also treats complete, possibly nonperiodic profiles and gives a length bound. The original calculation below is retained for comparison.

Normalize the positive dilation rate to one and put the similarity center at the origin. There exists an open tube \(U\) about the Bernoulli support orbit in \(\mathbb R^4\) with the following property. Every oriented closed free-elastic similarity profile whose *whole support trajectory* lies in \(U\) has rotation rate zero and belongs to the known branch through the Bernoulli lemniscate, up to a rotation of the plane, arclength origin and covering. Each member has reflection axes. The closing members have rational half-return angle divided by \(\pi\). No restriction on pitch, winding or covering is imposed in this implication. After shrinking the angle interval, the known branch members in that interval remain in \(U\).

For every fixed finite length bound \(H\), a sufficiently thin tube contains only the Bernoulli profile and its covers among the closed profiles of length at most \(H\). In particular each fixed covering of Bernoulli is locally isolated among closed normalized similarity solutions in the constant-speed \(C^1\) topology on a fixed parameter circle, modulo the indicated rigid freedoms. Closeness of an unparametrized plane image alone is a different hypothesis. The theorem concerns similarity profiles, and makes no assertion on decay of general perturbations under the evolution.

The proof below uses outward-rounded Arb integration of the **unrestricted** transverse return and its pitch derivative. The original symmetric branch and its geometric periods have separate Lean proofs. The unrestricted return integration and the local exhaustion argument below are a computer-assisted mathematical proof. [Returning branch and exact Bernoulli member](../ZeroAngleBranch/KernelCertificate.md) · [Geometric periods](../ZeroAngleBranch/FixedWinding.md) · [Reproducible return calculation](certify_return.py)

## Section and normalization

Take \(T=X_s,\ N=JT,\ P=X\cdot N,\ Q=X\cdot T\), where \(J\) is positive quarter-turn. Write \(v=k_s\). A similarity generator with dilation coefficient \(\alpha>0\), angular coefficient \(\omega\) and constant translation can be centered uniquely since \(\alpha I+\omega J\) is invertible. Scaling the centered profile by \(\alpha^{1/4}\) gives dilation one and pitch \(b=\omega/\alpha\). In arclength the normalized support system is
\[
 z' = F_b(z)=(v,-k^3/2-P-bQ,-kQ,1+kP),\qquad z=(k,v,P,Q).
\]
Reconstruction uses the tangent angle \(\phi' =k\) and \(X=QT+PN\). A plane rotation and a choice of arclength origin account for the freedoms lost in the support system.

Let \(d=(15/2)^{1/4}\) and take the Bernoulli point \(z_*=(3/d,0,-d,0)\). Its support period is \(T_*=4dK(-1)\), where \(K\) uses the elliptic **parameter**. Indeed the inverse arclength clock has derivative \((1+\cos^2 u)^{-1/2}\) in the unscaled phase, and runs through \(2\pi\) in one full oscillation. This is the first support period because \((k,v)\) traverses one nonconstant oscillator period, with its positive curvature maximum only once. See the explicit Bernoulli model in the branch certificate.

Use the local section \(Q=0\) about \(z_*\), in coordinates \(x=(k,v,P)\). At the base \(Q'=-2\). Write \(R_b\) for the next return to this small section after one circuit, near \(T_*\). The polynomial flow and transversality give an analytic map of \(x,b\). Along the pure branch both endpoints of each shooting half-arc belong to the fixed plane of the reverser \((k,v,P,Q)\mapsto(k,-v,P,-Q)\). Reversibility returns **all four support coordinates** after two half-arcs, while the tangent angle advances by \(2\theta\). This gives an analytic embedded curve \(x(\theta)\) of genuine fixed points of \(R_0\). Analyticity follows from the invertible shooting Jacobian. Its tangent is nonzero since the smooth lifted full-return angle evaluated at \(x(\theta)\) is \(2\theta\).

## Complete variational calculation

Let \(\Phi_b^t\) denote the support flow. At the fixed physical time \(T_*\), integrate the state, the four columns \(D_z\Phi_0^{T_*}\), and the inhomogeneous column \(\partial_b\Phi_b^{T_*}|_0\). A homogeneous variation \((K,V,p,q)\) satisfies
\[
 (K,V,p,q)'=(V,-3k^2K/2-p,-KQ-kq,KP+kp).
\]
The pitch column starts at zero and has additional forcing \(-Q\) in its second row. For **each** column \(w\), the correction for the actual section-return time is \(w-F_0\,w_Q/(F_0)_Q\) at the endpoint. Keep its \(k,v,P\) entries. Let \(A=D_xR_0(x_*)\) and \(B=\partial_bR_b(x_*)|_0\). The check gives
\[
 17.5416867536<\operatorname{tr} A<17.5416867537,\qquad
 33.2397940955<\det[(A-I)e_k,(A-I)e_v,B]<33.2397940957.
\]
The checker starts directly from the exact algebraic radius and elliptic clock. On each of 256 cells it finds a box \(W\) with \(z_j+[0,h]F(W)\subset\operatorname{int} W\) for all 24 state and variational coordinates. It evaluates the Taylor coefficients through degree 18 at the initial box and the degree-19 remainder coefficient on \(W\). Every function of real intervals uses Arb at 192-bit precision. The output file records the two endpoints of each bound as integer mantissas and binary exponents. Reproduce with Python 3 and python-flint using the command below. [Outward-rounded data](return.json)

~~~
python certify_return.py
~~~

The four-dimensional vector field has divergence zero. Liouville's formula therefore gives fixed-time determinant one. On the section the return preserves the flux density \(|1+kP|\,dk\,dv\,dP\), as follows by contracting the invariant volume form with the autonomous field and pulling back under the return. At a fixed point the initial and final densities agree and the signed Jacobian is \(+1\). Hence \(\det A=1\). The branch tangent supplies one eigenvalue \(1\). The remaining pair has product one and sum \(\operatorname{tr}A-1>16\), so the three eigenvalues are real, positive and distinct, with \(0<\lambda_s<1<\lambda_u\). The determinant test shows \(B\notin\operatorname{im}(A-I)\). This tests drift after projecting away both noncentral eigendirections.

## Periodic points of arbitrary order

First take \(|b|\) small. Parameterize the section near the fixed curve by \((a,y_s,y_u)\mapsto x(a)+y_s e_s(a)+y_u e_u(a)\). The two smooth real eigenvectors of \(D R_0(x(a))\) can be chosen on a small interval, because their eigenvalues are simple. Let \(\ell_a\) annihilate both and satisfy \(\ell_a x'(a)=1\). These coordinates are a local diffeomorphism. Define \(\beta(a)=\ell_a\partial_bR_b(x(a))|_0\). At \(a=0\) the two eigendirections span \(\operatorname{im}(A-I)\), so the positive determinant above gives \(\beta(0)\ne0\). Restrict to a closed parameter interval on which \(\beta\) has constant sign and \(|\beta|\ge\eta>0\).

Smooth Taylor expansion of the return in these coordinates gives, uniformly on a smaller tube, with \(Y=\max(|y_s|,|y_u|)\),
\[
 \begin{split}
 a^+ &= a+b\beta(a)+O((|b|+Y)^2),\\
 y_s^+ &=\lambda_s(a)y_s+O(|b|+Y^2),\\
 y_u^+ &=\lambda_u(a)y_u+O(|b|+Y^2).
 \end{split}
\]
The eigenvectors used here depend on the point of the fixed curve. In particular the center equation has zero linear term in \(y_s,y_u\); the formula for \(\ell_a\) includes the tilt of the transverse eigenspaces. Choose \(\rho<1\) bounding \(\lambda_s\) and \(1/\lambda_u\) on the interval. For any finite cycle contained in the section neighborhood let \(M=\max_j Y_j\). Iterating the stable equation from the past, and solving the unstable equation backwards from the future, gives \(M\le C(|b|+M^2)/(1-\rho)\) with the same constant for every cycle length. Shrinking the neighborhood absorbs the quadratic term, hence \(M\le C'|b|\). When \(b\ne0\) all center increments have the strict sign of \(b\beta\) since their error is \(O(b^2)\). Their sum over a cycle cannot vanish. At \(b=0\), \(M=0\) and every cycle consists of a single point of the fixed curve, with possible repeated traversals.

For the passage from maps to flows, the simple compact base support orbit has a tubular phase coordinate valued in \(\mathbb R/T_*\mathbb Z\), increasing with speed one along the base orbit. On a small tube its derivative along \(F_b\) stays positive for all sufficiently small \(|b|\). A local product flow box near \(z_*\), together with transversality \(Q'<0\) there, gives exactly one intersection with the chosen section per phase circuit for every orbit that remains in this tube. Existence follows from the opposite signs on two slices across the flow box and uniqueness from strict decrease of \(Q\); the rest of the base circuit lies outside the section patch. After shrinking the tube these crossings are in the section neighborhood above. Every closed profile in the tube thus gives a finite cycle regardless of how many times it circles the tube.

## Uniform control of pitch

An unrestricted sequence of closed trajectories contained in tubes shrinking to the compact Bernoulli orbit must have \(b\to0\). To see this, on the base orbit \(P=-5k^3/18,\ Q=5kv/6,\ v^2+k^4/9=6/5\). Wherever \(Q=0\), one has \(Q'=1\) if \(k=0\) and \(Q'=-2\) if \(v=0\). A fixed compact tube therefore has \(Q^2+(1+kP)^2\ge m>0\) and \(|Q''|=|vP-k^2Q|\le C\). For any closed support trajectory there, let \(D\) be the mean of \(Q^2\) over its period. Integration by parts gives \(m\le D+C\sqrt D\), a uniform positive lower bound on \(D\). A second integration by parts gives
\[
 bD=\operatorname{mean}\{v(1+kP)-(k^3/2+P)Q\}.
\]
All quantities on the right are bounded in the compact tube, hence so is \(b\).

Choose points with \(|Q|\ge\sqrt D\). Along a subsequence their states and pitches converge to \(z_0\) on the Bernoulli orbit and \(b_*\). Continuous dependence on every fixed sufficiently short time interval puts the \(F_{b_*}\)-solution through \(z_0\) in the Bernoulli orbit. Its velocity is thus tangent to that orbit. At \(z_0\), \(Q\ne0\) implies \(v\ne0\), by the exact Bernoulli identity for \(Q\). Both vector fields have first component \(v\), forcing their tangent proportionality factor to equal one. Their second components now give \(b_*Q=0\), hence \(b_*=0\). This proves the required uniform smallness in a sufficiently thin tube. The previous section now forces \(b=0\) exactly.

## Closure and isolation of a finite cover

Fixed support data reconstruct the existing reflected profile uniquely up to rotation and arclength origin. It closes precisely when \(\theta/\pi=p/q\) is rational; the primitive arclength period is \(2qL(\theta)\) in lowest terms. For length bounded by \(H\), the positive lower bound on the half-length bounds \(q\). A sufficiently small interval of these angles then contains only the zero fraction. The zero-angle member is exactly Bernoulli.

For the normalized \(C^1\) statement use constant-speed maps on \(\mathbb R/\mathbb Z\) converging to a fixed finite cover of Bernoulli. Their full lengths \(L\) converge to its length. With \(E=\tfrac12\int k^2,\ F=k''+k^3/2,\ M=\max |k|\), the closed similarity identities \(\int F^2=E\) and the closed-curve stress bound \(M^6\le 2^{24}E^2\) imply \(E\le128^3 L^3\). Also \(\max |v|\le\sqrt{LE}+LM^3/2\) by integrating \(k''\) from an extremum of \(k\). The \(C^1\) convergence gives bounded \(P,Q\) and a positive lower bound on \(\int Q^2\), since the Bernoulli \(Q\) is not identically zero. As \(\int(P+bQ)^2=E\), the pitches stay bounded. The polynomial equations now bound \(v'\). On the fixed circle these estimates give uniform compactness of \(k,v\), since the arclength-to-parameter factor is \(L\). Every subsequential limit equals the Bernoulli curvature and its arclength derivative by passing to the integrated equations \(T_s=kN,\ k_s=v\) and the \(C^1\) limit of positions. The whole support trajectories therefore enter the tube. Length-bounded isolation applies, and convergence of lengths fixes the number of traversals. The stress and compactness estimates are recorded in the existing project. [Length-capped curvature bounds](../RadiusBounds/PrimitiveLimitsAndFourierReduction.md)

The argument is local around the full Bernoulli support orbit. Classifying profiles whose support trajectories leave every such tube remains a separate part of the original question. [Miura and Wheeler, The free elastic flow for closed planar curves](https://arxiv.org/abs/2404.12619)
