# Unrestricted local classification at five reflected expanders

At each of the five profiles below, there is an open tube around the entire primitive support orbit in which every closed normalized free-elastic similarity solution has zero pitch and comes from the corresponding reflected family. The profile itself and each fixed finite cover are isolated among closed normalized similarity solutions in the constant-speed \(C^1\) topology, modulo plane rotations and arclength origin. Within the tube the unmarked full geometric period may be arbitrarily large. The classification includes unknown solutions without an assumed axis, independent of their pitch or covering.

The rows are normalized as in the [Bernoulli local classification](../BernoulliReturnClassification/BernoulliLocalClassification.md). The bounds were obtained with outward-rounded Arb on the physical ODE. Local exhaustion uses the argument below and in the linked proof. The [initial profile certificates](../TwoInflectionProfiles/TwoInflectionProfiles.md) identify the actual roots. [Return and pitch computation](five_returns.py) · [Exact interval endpoints](five_returns.json)

| Half-angle \(\theta_0\) | Return trace, rigorous interval | Pitch minor, rigorous interval | Lower bound on \(\max(|Q|,|Q'|)\) |
|---|---:|---:|---:|
| \(\pi\) | \((-22.80,-22.79)\) | \((79.05,79.06)\) | \(0.22\) |
| \(-\pi\) | \((56.68,56.69)\) | \((136.36,136.37)\) | \(0.43\) |
| \(2\pi\) | \((-148.26,-148.25)\) | \((-4.32,-4.31)\) | \(0.27\) |
| \(-2\pi\) | \((266.57,266.58)\) | \((44.07,44.09)\) | \(0.18\) |
| \(\pi/6\) | \((-1.381,-1.380)\) | \((2.788,2.789)\) | \(1.06\) |

## Actual section derivative from a reflected half-arc

Use \(z=(k,v,P,Q)\), \(v=k_s\), and \(F_b=(v,-k^3/2-P-bQ,-kQ,1+kP)\). Each of the five profiles has \(z(0)\) and \(z(L)\) in the fixed plane of \(S=\mathrm{diag}(1,-1,1,-1)\). Reflection of the first half gives a support period \(2L\). The validated half-arc has exactly one simple curvature zero and has nonzero curvature at each endpoint. Consequently in \(2L\) there are exactly two simple zeros. A nonconstant periodic curvature function with only simple zeros has an even number of sign changes in every period. If the primitive support period divided \(2L\) more than once, it would have at least two simple zeros per traversal, contradicting the count. Thus \(2L\) is the primitive support period for all five rows. This argument concerns the support state; the frame can require several more circuits.

The original radius-\(2^{-40}\) root is independently re-isolated in a smaller cube of radius \(2^{-68}\). The point Newton iterations choose the center of the smaller cube. The proof of existence and uniqueness uses the subsequent residual and Jacobian over that cube, with \(\|I-CJ\|+\|CF\|/r<1\), and checks containment inside the original cube. The nonsingular true shooting Jacobian also continues the root analytically as the prescribed half-angle varies. Two successive reflections return the support state for every nearby angle; the full return angle \(2\theta\) has nonzero derivative as a function of this parameter. This makes the continued marked roots a regular curve of section fixed points.

Let \(H=D_z\Phi_0^L(z(0))\), \(w=\partial_b\Phi_b^L(z(0))|_0\), with the derivative taken at fixed time. Contrary signs of pitch are exchanged by reflection:
\[
 \Phi_b^L=S(\Phi_{-b}^L)^{-1}S .
\]
At \(z(L)\) the spatial and pitch derivatives of the second half-flow are \(S H^{-1} S\) and \(S H^{-1}w\). Composing both halves gives the full fixed-time derivatives
\[
 M=S H^{-1} S H,\qquad b_{\mathrm{col}}=S H^{-1}(I+S)w .
\]
The endpoint equals the initial support state. Correct each full derivative column \(y\) to \(y-F_0y_Q/(F_0)_Q\) there to account for the section return time. Restriction to the section coordinates \(k,v,P\) gives the \(3\times3\) matrix \(A\) and column \(B\). The pitch minor in the table is \(\det[(A-I)e_k,(A-I)e_v,B]\). The code checks \((F_0)_Q\ne0\).

The half-arc integrations use 320 interval Taylor steps of order 20, with Picard tubes for state and all five variational columns. Bounding \(\max(|Q|,|1+kP|)\) away from zero on every tube checks the last table column. Reflection preserves both absolute quantities. The re-isolation uses separate order-27 interval shooting. To reproduce, install python-flint and run the checker in this repository with its two sibling research folders present.

~~~
python five_returns.py
~~~

## Exhaustion without imposed symmetry

The full section return has determinant one at the fixed point because it preserves the density \(|1+kP|\), and has eigenvalue one with the known branch tangent. For every row \(|\operatorname{tr} A-1|>2\), so the other eigenvalues form a distinct real reciprocal pair with \(|\lambda_s|<1<|\lambda_u|\). For the three rows of negative trace, both multipliers are negative. In the finite-cycle estimate one uses \(\rho=\sup\max(|\lambda_s|,|1/\lambda_u|)<1\) and bounds the absolute values of both normal coordinates. The nonzero pitch minor implies that the pitch column projects nontrivially onto the branch tangent along these stable and unstable directions. The resulting center drift has one sign all along any sufficiently small putative periodic cycle with \(b\ne0\); for \(b=0\), a cycle must lie entirely on the fixed curve. The tube and section construction in the [Bernoulli proof](../BernoulliReturnClassification/BernoulliLocalClassification.md) uses only that the base support orbit is a simple embedded periodic orbit and that the chosen section is transverse. Both have been checked here.

The last column of the table also gives the pitch estimate for arbitrary closed orbits in tubes shrinking to any one of these five profiles. The argument by periodic integration gives a positive lower bound on mean \(Q^2\) and a finite bound on pitch. Take a convergent subsequence at points with \(|Q|\) bounded away from zero. The limiting field \(F_{b_*}\) must be tangent to the reference support orbit there. Its third and fourth components \((-kQ,1+kP)\) are independent of pitch, and cannot both vanish when \(Q\ne0\). Comparison with \(F_0\) therefore fixes the tangent proportionality factor at one and forces \(b_*=0\). Arbitrary-pitch closed trajectories thus enter the small-pitch regime where the drift argument applies.

A closed geometric profile must traverse the primitive support period an integer number of times, and its frame must close. For \(\theta/\pi=p/q\) in lowest terms this requires a multiple of \(q\) circuits. The nearby symmetric branch retains a simple curvature zero on each half and no other zeros by transversality and compactness, so its primitive support period is still \(2L(\theta)\). Bounding the total geometric length bounds \(q\) uniformly. Each of the five base angles is rational, hence is isolated among the allowed fractions of bounded denominator in a small interval. The \(C^1\) compactness argument for fixed covers applies because these finite reference profiles have \(Q\) nonzero somewhere. This identifies all nearby closed profiles at bounded length and all periodic support orbits trapped in each indicated tube. The argument gives no exhaustion between the tubes.
