# Four closed elastic expanders with exactly two simple inflections

A primitive closed homothetic expander of the planar free elastic flow can have exactly two simple inflections and exactly **two, four, seven or nine ordinary transverse double points**. The four examples below have no other self-intersections. Their signed turning numbers in the indicated orientations are respectively $1,-1,2,-2$. In particular two simple inflections do not characterize Bernoulli's lemniscate, which has turning number zero and one ordinary double point on its primitive traversal. Exhaustiveness of the four nonzero-turn examples remains open. The case with both zero turning and precisely two simple inflections also remains open.

The same calculation also gives a smooth **embedded** homothetic expander with twelve simple inflections and turning number one. This fifth example has sixfold rotational symmetry. The parameter box and its sector estimates are certified directly from the physical ODE. The earlier asymptotic theorem proves embeddedness for all sufficiently large symmetry orders using the Andrews–Wheeler branch. Its argument does not specify the threshold. [Asymptotic result](../EmbeddedJellyfish/EmbeddedJellyfish.md) · [Andrews and Wheeler, Fig. 3 and §2.6](https://arxiv.org/html/2601.21227v1#S2.SS6)

## Real shooting parameters and geometric conclusions

Normalize the positive dilation coefficient to one. Put the expansion center at the origin, $T=(-\sin\phi,\cos\phi)$, $N=JT$, $p=X\cdot N$ and $q=X\cdot T$. In arclength the actual expander equation is

$$ (k,v,p,q,\phi)'=(v,-k^3/2-p,-kq,1+kp,k). $$

Start at $(k_0,0,-d,0,0)$, so $X(0)=(d,0)$. The three shooting parameters are $(d,k_0,\ell)$. Prescribe the terminal seam angle $\delta$ and solve $(v(\ell),q(\ell),\phi(\ell)-\delta)=0$. There is a unique root in each closed maximum-norm box of radius $2^{-40}$ about the exact decimal centers recorded in the checker. The displayed values are rounded.

| $\delta$ | $d$ | $k_0$ | $\ell$ | Primitive turning number | Simple inflections | Double points |
|---|---:|---:|---:|---:|---:|---:|
| $\pi$ | 0.38115134 | 0.47589511 | 5.67881193 | 1 | 2 | 2 |
| $-\pi$ | 1.67428482 | 1.99380379 | 6.49819060 | −1 | 2 | 4 |
| $2\pi$ | 1.12023569 | 1.35048680 | 8.22362225 | 2 | 2 | 7 |
| $-2\pi$ | 1.69975393 | 2.02258320 | 9.01200680 | −2 | 2 | 9 |
| $\pi/6$ | 2.72101175 | 2.39962695 | 2.51766396 | 1 | 12 | 0 |

## Existence of the actual roots

The checker integrates the physical state and its first two initial-data variations. For $(K,V,P,Q,H)=(\partial k,\partial v,\partial p,\partial q,\partial\phi)$ the variation satisfies

$$ (K,V,P,Q,H)'=(V,-3k^2K/2-P,-Kq-kQ,Kp+kP,K). $$

The initial columns are $(0,0,-1,0,0)$ and $(1,0,0,0,0)$. Differentiation in the third parameter, the physical endpoint time, gives the original vector field at the endpoint. Existence, uniqueness and differentiability in the inputs on the computed tubes follow from the smooth polynomial field.

Each step first encloses the whole local solution, also for uncertain parameters. With incoming interval $Z$, the code finds a box $B=Z+[-w,w]$ satisfying $h_{\max}\sup_B|f|<w$ componentwise. Picard existence and the first-exit estimate justify the tube. Polynomial coefficient recursion in the differential equation gives Taylor coefficients through order 15 at the incoming box. The order-16 coefficient evaluated over the whole tube bounds the Lagrange remainder. The time step is the same uncertain $\ell/N$ throughout the calculation. Interval propagation allows independent occurrences to vary, which preserves inclusion. All arithmetic uses outward-rounded Arb balls at 192-bit precision.

Let $G$ be the actual three-coordinate terminal residual, $c$ the box center and $r=2^{-40}$. The calculation encloses $G(c)$ by a separate point-input integration. It encloses $DG$ over the entire box by the augmented integration. With a nonsingular dyadic matrix $C$ chosen near the midpoint inverse, it verifies

$$ \frac{\|CG(c)\|_\infty}{r}+\sup_{\|u-c\|_\infty\le r}\|I-CDG(u)\|_\infty<1. $$

The first term is below $0.021$ for every box. The second is below $0.00024$. Thus $u\mapsto u-CG(u)$ is a contraction of the closed box into itself. Its unique fixed point gives the claimed root. [Shooting and inflection checker](certify.py)

## Closed physical curves and simple zeros

The reconstruction $X=qT+pN$ gives $X'=T$. At each seam $q=v=0$, so $X$ lies on the normal line through the origin. Reversing arclength and reflecting across that line sends the terminal state to itself. The symmetry map on the four support coordinates is $(k,v,p,q)\mapsto(k,-v,p,-q)$ and the angle maps to $2\delta-\phi$. Uniqueness gives smooth continuation. A reflected pair changes the tangent angle by $2\delta$ and rotates the whole arc about zero by $2\delta$. For the first four rows one pair therefore closes with period $2\ell$. For the last row six pairs close with period $12\ell$. Applying the normalized dilation $r(t)=(1+4t)^{1/4}$ and the tangential reparametrization gives the actual pure-normal free elastic flow.

On every initial arc the checker certifies positive curvature before one short block, strictly negative curvature derivative on that block, and negative curvature afterwards. The intermediate value theorem gives one simple zero per arc and neither endpoint has zero curvature. For each of the first four rows the full parameter circle has two simple zeros, with opposite derivative signs. A smaller period would repeat the unique upward crossing. Each curve is therefore primitive. The distinct crossing counts distinguish their similarity classes without using the normalization.

There is a general symmetry restriction here. For a primitive closed real-analytic immersion of nonzero turning number with just two simple curvature zeros, every orientation-preserving plane isometry preserving its image is the identity. To see this, an isometry of the image lifts to an arclength shift or a reversed shift. Indeed a finite cover by compact embedded analytic subarcs gives a subinterval on which one can use an inverse chart. Unit speed makes this local reparametrization a shift or a reversed shift, and analytic continuation gives it for all real arclength. Nonzero turning excludes a reversed shift for an orientation-preserving isometry. The resulting shift preserves curvature and its derivative and fixes the unique upward zero modulo the period. It therefore fixes the curve pointwise. Three noncollinear points force the isometry to be the identity. A Euclidean symmetry group of a compact image has a common fixed point (for example the center of its smallest enclosing disk). Consequently the full symmetry group is trivial or consists of a single reflection and the identity. All four certified examples realize the latter case.

## Exhaustion of self-intersections

On each of the first four parameter circles use $2N$ equal cells, reflecting the initial arc across the horizontal axis. Their physical lengths are $h=\ell/N$. If $i,j$ have cyclic mesh distance $d$, any two labels in those cells are joined by an arc of length at most $(d+1)h$. If $(d+1)h\max|k|<\pi/2$, the tangent has positive projection on its direction at the first label throughout this arc. Distinct labels there cannot meet. This includes common cell boundaries, which represent only one circle label. For all other pairs, intersect the two coordinate enclosures of $X$ computed from the node and the whole-cell tangent interval. Disjoint boxes exclude a meeting.

For every remaining group of cell pairs evaluate the two-coordinate map $X(s)-X(t)$ on a rectangle containing the entire group. Its derivative columns are the two signed tangent vectors times $h$ when the labels are measured in mesh units. A second preconditioned contraction test locates a unique zero in each rectangle, and its interval Jacobian determinant excludes zero. All labeled ranges belonging to distinct preimages are pairwise disjoint. This excludes triple points and proves that the counts in the table exhaust all self-intersections. The exact label ranges, determinant enclosures and contraction bounds appear in the individual receipts. [Pair checker](crossings.py) · [Two crossings](profile0.json) · [Four crossings](profile1.json) · [Seven crossings](profile2.json) · [Nine crossings](profile3.json)

## The embedded sixfold example

For $\delta=\pi/6$, put $X=(x,y)$ and $D=\sin\delta\,x-\cos\delta\,y$. On the whole arc the interval replay gives $(y-x)'=\cos\phi+\sin\phi>2/5$, so this arc is injective. On its first eighth the checker gives $y'>1/2$, and on the rest it gives $y>0$. On the final eighth it gives $D'<-1/2$, and before that $D>0$. As $y(0)=D(\ell)=0$, the entire arc interior lies strictly in the sector bounded by its two seam rays. The certified $p(\ell)<0$ places the terminal point on the positive ray of angle $\pi/6$. Each of the twelve reflected arcs thus lies in its own open sector apart from its two endpoints. Each seam has just the common endpoint of the two neighboring arcs. The full map of the parameter circle is injective and hence a smooth embedding. [Sixfold receipt](profile4.json) · [Lean parameter-circle gluing](../../SolitonClassification/JellyfishSectorCircle.lean)

## Reproduction and scope of verification

With Python 3 and `python-flint` 0.9.0, run `python verify_all.py` in this directory, with assertions enabled. It recomputes the five JSON receipts from the stated decimal boxes and the physical polynomial ODE. Each Arb endpoint is recorded as an exact signed integer mantissa and power-of-two exponent. No numerical root finder is needed for verification. [Run all five certificates](verify_all.py)

In Lean, `closed_evolution_of_box` takes differential and enclosure inequalities for the actual terminal map and derives its unique zero, smooth closed unit-speed Cartesian profile, prescribed total signed curvature and a pure-normal elastic evolution with the correct initial positions and length. `two_inflections_of_half` transfers the half-arc zero and its transversality to the full period. In the repository's six-coordinate field the second state coordinate is $v/8$. The terminal residual uses the actual $v$. Our coordinate drawing uses a fixed quarter-turn of the repository's Cartesian convention. The concrete dyadic enclosures, the five numerical box instances and their crossing counts are currently verified by the external Arb programs. The main geometric claims combine these interval certificates with the real proofs above. [Actual shooting map to physical evolution](../../SolitonClassification/AxisReturnCertificate.lean) · [Reflection and two-inflection bridge](../../SolitonClassification/AxisReturnProfiles.lean)
