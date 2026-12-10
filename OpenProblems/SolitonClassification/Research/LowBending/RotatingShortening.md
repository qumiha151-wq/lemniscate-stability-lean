# Rotation and local shortening in closed free-elastic similarity profiles

Let a smooth unit-speed closed plane immersion have position $X$, unit tangent $T$, left normal $N$, signed curvature $k$, and force $F=k_{ss}+k^3/2$. Fix a similarity center $O$, positive dilation coefficient $a$, and angular coefficient $b$. Set $P=(X-O)\cdot N$ and $Q=(X-O)\cdot T$. The normal profile equation in this convention is $F=-aP-bQ$. In the purely normal free elastic flow the velocity is $-FN$, hence the local arclength rate is $kF\,ds$.

## An obstruction at small curvature

For a closed profile with nonconstant curvature and $b\ne0$, every $\varepsilon>0$ admits a nonempty open arc on which both $|k|<\varepsilon$ and $kF<0$. Equivalently, if $kF\ge0$ everywhere in even one band $|k|<\varepsilon$, the same curve satisfies the pure dilation equation $F=-aP$ at the original center. The theorem allows arbitrary bending energy, turning number, self-intersections and coverings. [MaterialShortening.lean](../../SolitonClassification/MaterialShortening.lean)

To prove this, substitute $P'=-kQ$ and $Q'=1+kP$ into the derivative of the force, obtaining $F'=k(aQ-bP)-b$. In particular every common zero of $k,F$ has $F'=-b$. The one-sign curvature theorem implies that a nonconstant closed similarity profile assumes both strict curvature signs. [MaterialShortening.lean](../../SolitonClassification/MaterialShortening.lean)

Suppose $kF\ge0$ on $|k|<\varepsilon$, and set

$$
G=k+\max(\varepsilon-|k|,0)F.
$$

Wherever $k\ne0$, $G$ has its strict sign. Every zero of $G$ consequently satisfies $k=F=0$. For $b>0$, $F'<0$ at every such zero, so $F<0$ immediately to its right. There the cutoff is positive and the sign hypothesis implies $k\le0$, hence $G<0$. A continuous periodic function taking both signs cannot have negative values immediately to the right of every root. Indeed, take the last root between a negative value and a subsequent positive one, and apply the intermediate value theorem once more. For $b<0$ apply the same argument to $(-k,-F)$. Strict inequalities persist on an open arc by continuity. [OneWayPassage.lean](../../SolitonClassification/OneWayPassage.lean)

The exceptional case consists of centered circles, including multiple covers. The formal theorem gives $K\ne0$, $K^4=2a$, $k\equiv K$, $Q\equiv0$, and $|X-O|^2=1/K^2$, together with an arclength parametrization $O'+A e^{iKs}$, $A\ne0$. Since $Q\equiv0$, every angular coefficient yields the same normal profile equation on a centered circle. [MaterialShortening.lean](../../SolitonClassification/MaterialShortening.lean)

## Opposite force passages at a transverse double point

Suppose $X(l)=X(r)$ and the tangents there are linearly independent. Assume the force changes strictly from negative to positive at $l$ and strictly from positive to negative at $r$. Then $b=0$, the crossing is the similarity center, and $k(l)=k(r)=0$ with $k'(l)k'(r)\ne0$. The whole profile satisfies $X(2l-s)=2O-X(s)$; the same formula holds with $r$ in place of $l$. [OppositeForceCrossing.lean](../../SolitonClassification/OppositeForceCrossing.lean)

At the double point, the two independent zero-force equations imply $X(l)=O$. At each center visit the force derivatives are

$$
 F'=-b,\qquad F''=ak,\qquad F'''=2ak'+bk^2 .
$$

The opposite passages give opposite weak derivative signs and hence $b=0$. A horizontal strict sign passage has vanishing second derivative, giving $k(l)=k(r)=0$. In the pure dilation equation a centered inflection with $k'=0$ would produce the straight-line support solution by ODE uniqueness, contradicting periodic tangential support. Global half-turn symmetry follows from uniqueness for the same autonomous support system after reversing arclength about the center visit. [CenterForceJets.lean](../../SolitonClassification/CenterForceJets.lean) · [DoubleForceCenter.lean](../../SolitonClassification/DoubleForceCenter.lean) · [ForceSignPassage.lean](../../SolitonClassification/ForceSignPassage.lean)

## A half-angle estimate for every returning arc

For a returning arc of length $d$, squared-curvature integral $B$, and signed turn $\tau$, the inequality $dB\ge32\sin^2(\tau/4)$ holds. Indeed, choose the lifted tangent angle $f$ relative to the midpoint of its two endpoint angles and set $w=\cos(f/2)$. Closure gives $\int \cos f=0$, so $\int w^2=d/2$; integration of $2(\sin(f/2))'=kw$ gives $\int kw=4\sin(\tau/4)$. Cauchy–Schwarz yields the claim. [ReturnTurnBound.lean](../../SolitonClassification/ReturnTurnBound.lean)

If two successive returning arcs make a zero-turn closed immersion, their signed turns are $\tau,-\tau$. Adding the bounds gives $U=L\int k^2\ge128\sin^2(\tau/4)$. If $U\le36\pi$ and a nonnegative corner angle satisfies $|\tau|+\beta=2\pi$, Lean gives $\beta>1.39$ radians. The sharper two-sided interval $1.50<\beta<1.93$ in the previous report uses a separate exact-integer certificate. [ReturnTurnBound.lean](../../SolitonClassification/ReturnTurnBound.lean) · [Crossing angle report](LeastProfileGeometry.md)

The project gives a computer-assisted example of a genuinely rotating closed noncircular profile. Its primitive turning number has absolute value 51. The orbit enclosure uses rigorous external ball arithmetic. Lean verifies the stated deductions from rational enclosures. Classification of all rotating profiles and uniqueness of a least-energy noncircular profile remain open. [Fifty-block rotating example](../../RotatingCertificate/RationalRotationFifty/FiftyBlockRotation.md)
