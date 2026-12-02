# Three fixed material points prevent migration on the rotating example

There are three fixed normal material labels on the certified primitive rotating elastic flow whose triangle contains a disk about the similarity centre at every physical time. At initial scale the disk radius is at least \(3/20\). It grows with the scale thereafter. Every individual one of these labels goes arbitrarily far into both sides of every given line. Each selected **pair** also does so simultaneously, while the three labels together always have the centre in their triangle. The quantifiers here concern the same labels followed through time. [Normal material motion](RotatingMaterialPaths.md)

## Identifying the labels

Use the validated clock and support data of the primitive rotating profile, initial dilation coefficient \(a=1\), rotation coefficient \(0.10<\omega<0.11\). Its normal material equation in the similarity clock is \(\xi'=-h(\xi)\), where \(h=q-\omega p\). Search three disjoint cells of the signed integer-node integration in its primitive period. In each specified cell the actual \(h\) is negative at the left endpoint and positive at the right endpoint. By continuity there is a point with \(h=0\); the constant label there solves the material equation. Any such zero in the cell is suitable. [Source of the node enclosures](../../../SolitonClassification/SolitonClassification/Rotating/IntegerGlobalNodePositions.lean)

The initial positions of the three labels relative to the similarity centre satisfy the following box bounds, in hundredths of a unit.

|Label|Signed cell|Horizontal coordinate multiplied by 100|Vertical coordinate multiplied by 100|
|---|---:|---:|---:|
|A|−3971|[−1, 4]|[−127, −122]|
|B|−1508|[−528, −523]|[41, 46]|
|C|2313|[553, 558]|[18, 23]|

The new replay verifies both full decompressed tape hashes and uses the previously validated sub-nanounit bounds for the true interior nodes. At the left node, the identities \(x=q\cos\theta-p\sin\theta\), \(y=q\sin\theta+p\cos\theta\) give position enclosures. Sine and cosine use the degree-120 Taylor polynomial, the exact rational Lagrange remainder bound \(|\theta|^{121}/121!\), and the unit Lipschitz bound for uncertainty in the argument. From that node to any point of the cell, each coordinate changes by less than \(1/125\) by physical unit speed and the certified step length. All interval operations in the replay use rationals. [Executable interval proof](stationary_triangle.py) · [Exact node and sign record](stationary_triangle.json) · [Shared tape decoder](../ForceLobes/normal_cover.py)

## All similarity times

Take any point \(P\) in the centered square of half-side \(3/20\). The three oriented subtriangle areas for \(P,A,B,C\) have the same strict sign for all the displayed boxes. Dividing by their sum gives strictly positive barycentric weights for \(P\). Lean verifies the sign estimates, both coordinate identities, containment of the centered disk, and the impossibility of strict separation for any pair of similarity images of the three points. [Barycentric estimate](../../Migration/StationaryMaterialTriangle.lean) · [Three-label convex hull](../../Migration/StationaryTriangleHull.lean)

At similarity time \(\tau\) the three material positions are exactly \(e^{\tau+i\omega\tau}\) times their respective initial positions in centred coordinates. Their triangle thus contains the disk of radius \(3e^\tau/20\). For each pair there is a direction of strictly positive projection at both points. The directions \((-1,-1),(1,-1),(0,1)\) work for \(A,B\), \(A,C\), and \(B,C\), respectively. The direction inequalities are checked directly from the boxes. Given a target line, orient the rotating projection along that pair's direction, and then half a rotation later along its negative. These phases recur at arbitrarily late times, while the scale diverges. Consequently both points of the pair attain arbitrarily large positive projections together and arbitrarily large negative projections together.

The existence of the three zeros uses the intermediate value theorem and the validated integer-node data. The concrete box and endpoint-sign check is a separate exact interval replay. Lean verifies the geometric implications for every choice of positions in these boxes. The three persistent material points apply to this specific closed rotating solution; the general separation question for arbitrary closed free elastic flows remains open. [Verification record](StationaryTriangleVerification.json)

