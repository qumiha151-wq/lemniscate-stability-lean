# Time before two whole curves can be strictly separated

For a smooth global closed planar free elastic flow let \(K_s\) be the convex hull of the image at time \(s\). Write
\[
 \sigma(s)=\inf\{h>0: K_s\cap K_{s+h}=\varnothing\},\qquad \inf\varnothing=\infty .
\]
Fix \(a>0\). The first possible delay of whole-curve migration satisfies
\[
                      \int_a^\infty \sigma(s)^{-60/47}\,ds<\infty .       \tag{1}
\]
Moreover, for every \(A,B>0\), outside a set of starting times \(s>a\) of finite logarithmic measure, there exists one point \(p_s\) such that
\[
 \overline B(p_s,A s^{1/5})\subseteq K_v
       \quad \text{for every } s\le v\le s+B s^{47/60}.                   \tag{2}
\]
The same disk works for every pair of snapshots in that interval. The center may depend on the start. Whether there is any pair of strictly separated slices of a smooth closed free elastic flow remains open. [Miura–Wheeler, §1.2](https://arxiv.org/html/2404.12619v3#S1.SS2)

## An actual starting disk and its lifetime

Let \(W(s)\) be the minimum full width of the image, the distance between the closest pair of parallel supporting lines. It is positive. A regular closed plane curve cannot be contained in a line, since projection onto that line would attain an extremum where its tangent vanishes. Compactness of the unit directions and of a material period gives the minimum and continuity in \(s\). Putting \(D=\int(k_{ss}+k^3/2)^2\,ds_{\rm arc}\), the independent fifth-power strip theorem gives
\[
         W(s)^{-5}\le 2^{155}D(s),\qquad \int_a^\infty W(s)^{-5}\,ds<\infty .
\]
Here the strip half-width is \(W/2\), and the energy identity is \(E'=-D\). [Physical strip theorem](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/3766249a4087acc6013990a2294efc34c71db959/OpenProblems/LengthGrowth/LengthGrowth/ActualFlow/FifthRootWidthFlow.lean)

Let \(V(s)=\max_u|F(s,u)|\) in a material normal gauge. This is continuous on positive times by smoothness and compactness of the label circle. It belongs to \(L^{12/7}(a,\infty)\). For the estimate put \(Y=\int F_{ss}^2\,ds_{\rm arc}\). The periodic interpolation inequality gives \(V\le C[(D/L)^{1/2}+D^{3/8}Y^{1/8}]\). The first term is bounded by \(D^{3/5}\) since \(DL^5\ge1\), and \(D\) is integrable and bounded on every positive tail. The second term is \(D^{11/24}(D^{-2/3}Y)^{1/8}\). Raising it to \(12/7\) and applying Hölder uses the integrals of \(D\) and \(D^{-2/3}Y\) with weights \(11/14\) and \(3/14\). Lean also proves that the actual maximum is continuous from time zero and that its \(12/7\) power is integrable on the whole positive half-line. [Lean theorem for the physical maximum](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/3d90b75ed1f0ba2b5881355e330b66d8b0a3207c/OpenProblems/LengthGrowth/LengthGrowth/ActualFlow/MaterialForceMaximum.lean) · [Force dissipation and physical interpolation](../../../LengthGrowth/Research/ForcePersistence/ForceDissipationPersistence.md)

Extend \(V\) by zero before \(a\). Define its forward maximal average \(m(s)=\sup_{h>0}h^{-1}\int_s^{s+h}V(v)\,dv\). The supremum may be taken over positive rational \(h\), so \(m\) is measurable. It is bounded by twice the centered Hardy–Littlewood maximal function and belongs to \(L^{12/7}(\mathbb R)\). On the positive tail \(0<m(s)<\infty\): the actual force cannot vanish identically on a closed slice by the dilation identity, and \(V\) is bounded on compact intervals with an \(L^{12/7}\) tail. [Hardy–Littlewood strong maximal inequality, Proposition 1.1](https://www.math.ucla.edu/~tao/247a.1.06f/notes3.pdf)

Choose \(p_s\) as the centroid of a largest-area triangle in the initial image at time \(s\). In every unit direction some point of that image projects at least \(W(s)/3\) above \(p_s\). A material label moves by at most \(\int_s^v V\le (v-s)m(s)\). Thus the later support in every direction still exceeds \(p_s\) by at least \(W(s)/4\) whenever \(v-s\le W(s)/(12m(s))\). In particular the closed disk of radius \(W(s)/6\) is common to every hull in this interval. Both the center and the displacement are computed from the actual evolving curve. [Starting center](../../Migration/MaximumAreaCenter.lean) · [Common disk and force bound](../../Migration/WidthMotionClock.lean)

## Integrability and the exceptional times

The lower bound \(\sigma(s)\ge W(s)/(12m(s))\) follows from the common disk. The sets \(\{s:\sigma(s)<H\}\) are relatively open. If \(h<H\) witnesses disjointness, the same fixed delay still works for nearby \(s\) by continuous variation of compact convex hulls in Hausdorff distance. With \(q=60/47\), \(1/q=1/5+7/12\). Hölder, or the elementary inequality below, gives (1):
\[
        (W^{-1}m)^q\le \tfrac{12}{47}W^{-5}+\tfrac{35}{47}m^{12/7}.
\]
The inverse of an infinite delay is taken to be zero. [Formal integral comparison](../../Migration/WidthMotionClock.lean)

For (2) discard starts with \(W(s)<6 A s^{1/5}\) and starts with \(m(s)>[A/(2B)]s^{-7/12}\). The logarithmic measure of the first set is bounded by \((6A)^5\int W^{-5}\), and that of the second by \((2B/A)^{12/7}\int m^{12/7}\). At each retained start the actual initial disk has radius at least \(A s^{1/5}\) and lasts at least \(B s^{1/5+7/12}\), proving the claim.

The Migration Lean module checks the actual force-to-displacement inequality, the common-center disk conclusion and the \(60/47\) integral comparison from the two integrable inputs. The strong maximal theorem, its identification with the physical envelope, the measurability of the first disjointness delay and the final exceptional-set assembly are the mathematical steps above. The fifth-power width theorem is formally verified in the separate LengthGrowth project. [Verification record](Verification.json)
