# Three passages through a separating line

Suppose a smooth closed regular free elastic flow has its entire initial image above a line and its entire final image below that line. Strict separation persists on an open set of oriented lines. For almost every line in this open set, an open arc of material labels crosses the line at least three times in the order down, up, down. The middle crossings can be chosen on any prescribed component of the inverse image of that line. After shrinking the arc, all three crossings are transverse in time. This holds at turning number zero as well as at nonzero turning number. Material labels refer to the physical normal parametrization \(X_t=-FN\).

There is also a count that holds for every regular intermediate height. If the turning number is \(m\), each essential component of its inverse image contains at least \(|m|\) different spacetime points with horizontal tangent and positive elastic force, and at least \(|m|\) with horizontal tangent and negative force. Here horizontal means parallel to that line. Each contractible component contains at least one horizontal tangent of each force sign, for any \(m\). Different preimages can coincide in the physical plane.

## Why a material point must cross back

Use oriented Cartesian coordinates \((x,h)\), where \(h\) is signed height. In a normal material gauge write \(g=|X_u|>0\), \(T=(\cos\theta,\sin\theta)\), \(N=(-\sin\theta,\cos\theta)\), \(F=k_{ss}+k^3/2\). At a regular intermediate height \(c\), the inverse image in the compact material–time cylinder is a finite union of disjoint embedded circles. At least one is essential. Indeed the oriented boundary of \(\{h\ge c\}\) comprises the initial circle and the level circles with signs, so the sum of their material degrees is a generator. Each embedded essential circle has degree \(+1\) or \(-1\).

Orient each level component \(\Gamma\) by the tangent vector \((h_t,-h_u)\) in coordinates \((u,t)\). The horizontal derivative along this vector is
\[
 x_u h_t-x_t h_u=-g F .
\]
The horizontal coordinate is nonconstant on every component. At a maximum of its time coordinate the nonzero tangent to the level is purely spatial. The spatial tangent to \(X\) is then horizontal and nonzero, so the horizontal derivative is nonzero. A periodic nonconstant function has derivatives of both signs, hence \(F\) takes both strict signs on \(\Gamma\). [Swept critical values and regular level circles](../SimilarityReturns/SweptCriticalValues.md)

Call a line exceptional if somewhere on its inverse image both \(F=0\) and \(N\cdot e=0\), where \(e\) is its height direction. At a nonexceptional regular line the continuous map
\[
 \Gamma\longrightarrow \mathbb R^2\setminus\{0\},\qquad (u,t)\longmapsto(F,N\cdot e)
\]
meets both \(F>0\) and \(F<0\). If its product were everywhere nonnegative, it would lie in two disconnected opposite closed quadrants with their common vertex deleted. The two signs exclude this. Applying the same argument to \((F,-N\cdot e)\) excludes a nonpositive product. Thus the actual material velocity \(h_t=-F(N\cdot e)\) has both strict signs on every component, including an upward passage through \(c\).

At that upward passage choose two nearby times at which the same label is strictly below and then strictly above the line. The ordered heights at the two endpoints of the entire flow and these two interior times now alternate above, below, above, below. The strict inequalities persist for an open arc of labels. On each of the three disjoint time intervals the intermediate value theorem gives a passage. For three transverse passages choose in the open arc a regular value of the material projection of the compact level set. Its temporal crossings are finite and transverse. The first and third time intervals contain downward crossings, the middle interval contains an upward crossing. The selected crossings persist on a smaller open arc by the implicit function theorem. The middle crossing can first be continued from the prescribed component by that same theorem, since its time derivative is strictly positive.

For every fixed smooth direction, Sard's theorem excludes a measure-zero set of critical heights. These bad pairs are measurable on the two-dimensional space of lines by exhausting the spacetime domain and the direction chart by compact patches and taking the images of the closed critical sets. Fubini's theorem gives the joint null set. The exceptional pairs are null for a different reason. Work in the line chart \(h_\delta(x,y)=y+\delta x\). At a simultaneous zero of \(F\) and \(N_y+\delta N_x\) one has \(N_x\ne0\), \(\delta=-N_y/N_x\), and the exceptional line is the image of that spacetime point under the smooth map
\[
 (u,t)\longmapsto\big(-N_y/N_x,\ Y-(N_y/N_x)X_{\mathrm{horizontal}}\big).
\]
Here \(Y\) is the vertical position. At every positive time \(F\) is real analytic in arclength and is not identically zero by the dilation first variation. Its spatial zeros on the circle are finite. Fubini gives a spacetime null set on each compact interior patch. A differentiable map in equal dimensions sends this null set to a null set, and countable exhaustion proves the assertion on the open chart. Rotating coordinates supplies the remaining charts. All intermediate levels avoid the two time boundaries. [Spatial analyticity and nonvanishing of the force on a closed time slice](../SimilarityReturns/SweptCriticalValues.md)

In fact the generic conclusion extends to every smooth normal motion of closed regular immersions, with \(F\) denoting minus normal speed, even when the force has spatial plateaus. On the set \(F=0,\ F_s\ne0\), the implicit function theorem makes the zero set locally a smooth arc, whose image in line space is null. On \(F=F_s=0\), the actual identities \(X_t=-FN,\ T_t=-F_sN\) give \(X_t=T_t=N_t=0\). The time column of the derivative of the displayed map is zero, so these exceptional lines are critical values of a smooth map between two-dimensional manifolds. Sard's theorem gives a null set again. This argument also explains why counting the material crossings depends on the normal gauge.

## Horizontal contacts on a level component

Keep its flat material–time coordinates and put
\[
 Z=e^{i\theta},\qquad W=(F\cos\theta+i\,g\sin\theta)/|F\cos\theta+i\,g\sin\theta|.
\]
The level is regular, so the denominator is positive. The unit tangent to the oriented level is \(-W\). Write \(d\) for the material projection degree of the component and \(j\) for the degree of its flat unit tangent. The spatial tangent \(Z\) has degree \(md\) on the component since the entire cylinder retracts to a time slice. The maps \(ZW\) and \(Z\overline W\) have degrees \(md+j\) and \(md-j\), respectively.

The inverse image of \(+1\) under \(ZW\) consists exactly of horizontal contacts with \(F>0\). Indeed \(W=\overline Z\) there and the imaginary components of \(W,Z\) have the same strict sign away from zero. Hence both vanish and the real components agree. In the same way the inverse image of \(-1\) under \(Z\overline W\) consists exactly of horizontal contacts with \(F<0\). A continuous circle map of degree \(r\) takes every value at least \(|r|\) times at distinct source points. Lift to an interval of one period and use the intermediate value theorem at successive representatives of the target separated by \(2\pi\); a half-open parameter interval avoids duplication at the seam. This works for degenerate contacts as well.

Finally \(j=0\) on an essential embedded circle and \(j=\pm1\) on a contractible one. To check this in the flat cylinder with spatial period \(P\), use the conformal coordinate \(\exp(2\pi i(u+it)/P)\). Its derivative adds the material degree \(d\) to the tangent winding. Its image of an essential circle is a Jordan curve enclosing zero, with planar tangent winding equal to its winding \(d\) about zero. A contractible circle has \(d=0\) and planar tangent winding \(\pm1\). The two counts at the start follow. [Whitney, *On regular closed curves in the plane*](https://www.numdam.org/item/CM_1937__4__276_0/)

A family that carries all its material points one way through every intermediate line in an open set cannot therefore give a migrating normal elastic flow. The criterion permits highly folded material histories with repeated passages. No closed flow with strict separation of two entire images is constructed here. [Miura and Wheeler's original question](https://arxiv.org/html/2404.12619v3#S1.SS2)

## Verification

Lean checks the connected-component product obstruction, the one-sided derivative and three ordered material visits, persistence on an open arc for the true normal physical flow, the exceptional-line null bound from countable force-zero fibers, and the two distinct-point counts in terms of lifted angle increments. The existence and topology of regular level circles, the spatial analyticity input, and the regular-value and transversality arguments above are mathematical proofs in the text. [Physical material theorem](../../Migration/PhysicalMaterialRecrossing.lean) · [Exceptional line parameters](../../Migration/DegenerateTransitLines.lean) · [Distinct horizontal contacts](../../Migration/TransitTurningContacts.lean) · [Independent project check](Verification.json)

