# Transcendental curvature of the rotating two-crossing curve

There exists a primitive closed rotating solution of the free elastic flow with exactly two transverse double points whose signed arclength curvature \(k\) is transcendental over the field of meromorphic functions on the complex plane. Equivalently, no polynomial with globally meromorphic coefficients, at least one of them nonzero at a holomorphic point, can vanish at \(k(s)\) along a set of distinct real arclengths accumulating at any finite real point. The assertion concerns the physical signed curvature of the certified immersed curve. [Existence and transcendence](../../SolitonClassification/TranscendentalRotatingCurve.lean) · [Certified two-crossing evolution](../../SolitonClassification/Rotating/IntegerFinalDoublePoints.lean)

## Proof

The physical certificate supplies a period \(60<L<62\), a rotation coefficient \(1/10<b<11/100\), \(k(0)>7\), and a point \(t\) with \(k(t)<0\). Its Frenet representation has precisely the same coordinates, signed curvature, and period as the certified solution. If its curvature satisfied an algebraic relation, the algebraic-curvature classification would give a covered circle or a covered Bernoulli lemniscate. A circle has constant signed curvature, contradicting the two signs. The Bernoulli alternative forces \(b=0\), contradicting the certified rotation interval. This argument proves transcendence for every closed similarity curve with nonzero rotation coefficient and nonconstant curvature. [Frenet data](../../SolitonClassification/EllipticRotatingObstruction.lean) · [Algebraic-curvature classification](../AlgebraicProfileCurvature/AlgebraicProfileCurvature.md)

## Obstructions to continuation

Fix a meromorphic continuation of this real curvature germ on a topological covering of \(\mathbb C\setminus B\), where \(B\) is closed. At each sheet reachable from the starting point, the covering value must locally be the pullback of a normalized meromorphic function of complex arclength. Then at least one of the following holds.

* Some \(x\in B\) is approached by other points of \(B\).
* There is an isolated \(x\in B\) with the following property. For every \(r>0\), some reachable sheet based in \(0<|z-x|<r\) has infinitely many distinct lifted endpoints when the circle about \(x\) is traversed successively from that sheet.

Indeed, failure of the first alternative gives an isolating disk at each exceptional point. Failure of the second allows a further shrinking at each point so that every accessible winding orbit above that disk is finite. The finite-monodromy theorem then yields a global meromorphic trace, hence a linear algebraic relation for the curvature, a contradiction. This argument applies to any specified cover of a nonalgebraic physical curvature germ. It leaves open whether the two-crossing curve has a continuation on the complement of a closed discrete set. For a cover with redundant sheets, distinct lifted endpoints can represent equal scalar germs. [Winding obstruction](../../SolitonClassification/RotatingWindingObstruction.lean) · [Finite-monodromy theorem](../FiniteMonodromyCurvature/FiniteMonodromyCurvature.md)

