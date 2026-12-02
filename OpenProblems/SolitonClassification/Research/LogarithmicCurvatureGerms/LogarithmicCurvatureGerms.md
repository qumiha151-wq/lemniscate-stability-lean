# Scalar curvature germs after winding around an isolated parameter

Let \(x\) be an isolated excluded value of complex arclength, and suppose a scalar curvature branch \(F\) is meromorphic in normal form on
\[
D_R=\{z\in\mathbb C:\lvert e^z\rvert<R\}.
\]
The arclength on the base is \(s=x+e^z\). Assume that locally \(F\) is the pullback of a meromorphic germ in \(s\) satisfying the scalar free-elastic similarity equation, with positive dilation coefficient \(a\). For \(z_0\in D_R\) and \(n\ge 0\), let \(g_n(z_0)\) be the germ at \(z_0\) of \(z\mapsto F(z+2\pi i n)\).

There are two possibilities. In the first, \(F(z)=G(x+e^z)\) for a single meromorphic function \(G\) on the full disk \(\lvert s-x\rvert<R\), including its center. Every turn gives the same scalar germ. In the second, at **every** \(z_0\in D_R\) the germs \(g_0(z_0),g_1(z_0),\ldots\) are pairwise distinct. The criterion for the first possibility is equality after any two distinct nonnegative numbers of turns at any one logarithmic point. The value of \(F\) at that point alone does not determine its germ. [Local descent theorem](../../SolitonClassification/LogarithmicCurvatureDescent.lean) · [First-turn equivalence](../../SolitonClassification/LogarithmicGermDichotomy.lean)

## Why a finite period collapses to one turn

In the infinite case, the logarithmic coordinate is locally invertible at every point. The formal proof produces an explicit sequence of admissible meromorphic germs at one and the same ordinary arclength, each solving the scalar equation. Their pullbacks are the successive winding germs, and their ordinary germs are pairwise distinct. [Distinct ordinary arclength germs](../../SolitonClassification/OrdinaryScalarWindingGerms.lean)

Suppose \(g_i(z_0)=g_j(z_0)\) for \(i<j\). Both translates are normalized meromorphic functions on the connected half-plane \(D_R\). The identity theorem extends their agreement to that entire half-plane. With \(q=j-i\), the function \(F\) therefore has period \(2\pi i q\), and the change of variable \(w=e^{z/q}\) gives a curvature sheet on the punctured disk \(0<|w|<R^{1/q}\), projected by \(s=x+w^q\). The local representatives on that sheet satisfy the physical scalar equation. The isolated finite-branch descent result supplies a single normalized meromorphic representative on the original base disk. Pulling it back gives \(F\) on all of \(D_R\), so one turn already fixes every germ. [Propagation of a germ identity](../../SolitonClassification/LogarithmicCurvatureBranch.lean) · [Descent on the full base disk](../../SolitonClassification/ContinuationFullDisk.lean)

## Consequence for rotating physical curves

Suppose the signed curvature of a genuinely rotating noncircular closed similarity curve has a specified meromorphic continuation on a covering of \(\mathbb C\setminus B\) for a closed exceptional set \(B\). The covering is anchored at the actual real curvature germ, and on all reachable sheets its values have local meromorphic representatives in arclength. Then at least one of the following occurs.

* \(B\) has a finite accumulation point belonging to \(B\).
* There is an isolated \(x\in B\) such that each isolating disk at \(x\) carries an accessible logarithmic branch with pairwise distinct scalar winding germs at every logarithmic point.

To prove the assertion when \(B\) is discrete, lift \(z\mapsto x+e^z\) through each chosen accessible covering point. The resulting scalar function agrees with the chosen starting germ. If at every \(x\) some isolating disk gave repetition on every such branch, the preceding argument would furnish finite power charts realizing all admissible germs on those disks. The finite-power atlas would give a global meromorphic trace of the real curvature, contradicting its proved transcendence. The resulting infinite orbit is an orbit of scalar curvature germs and is independent of whether a chosen presentation uses duplicate sheets. [Lift from an accessible germ](../../SolitonClassification/LogarithmicCoverLifts.lean) · [Physical dichotomy](../../SolitonClassification/PhysicalInfiniteScalarWinding.lean)

The certified primitive solution with two transverse double points has this property for every continuation cover over the complement of a closed discrete set. The existence of such a cover for that particular solution remains open, as does the location of a first singular parameter. [Certified geometric example](../../SolitonClassification/TwoCrossingScalarWinding.lean) · [Transcendence of the actual curvature](../TranscendentalRotatingCurvature/TranscendentalRotatingCurvature.md)

