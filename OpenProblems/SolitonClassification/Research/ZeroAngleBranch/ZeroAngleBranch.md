# A two-sided interval of returning arcs through the Bernoulli lemniscate

For each nonzero integer $p$ there are infinitely many distinct primitive, closed, immersed homothetically expanding profiles of the free elastic flow with turning number $p$. Their numbers of simple inflections are unbounded. The construction fixes the expansion coefficient at one and the angular velocity at zero.

## The returning arcs

Write $d$ for the initial distance to the center, $k_0$ for initial signed curvature and $L$ for the length of a reflected half-arc. Set $r=2^{-16}$ and

$$
c=(1.6548754598234365,\;1.8128252384140608,\;4.3391787008426892).
$$

For every $|\delta|\le r$ there is exactly one $u=(d,k_0,L)$ with $\|u-c\|_\infty\le r$ for which the half-arc ends at a second normal seam and its tangent turns through $\delta$. All half-arcs from this parameter box have exactly one inflection. It lies in the interior and the curvature derivative there is strictly negative. The shooting Jacobian is invertible throughout the box.

For arclength $s$, solve

$$
k'=v,\qquad v'=-k^3/2-p,\qquad p'=-kq,\qquad q'=1+kp,\qquad \phi'=k
$$

with initial state $(k_0,0,-d,0,0)$. Here $p,q$ denote the normal and tangential support coordinates. Evaluate $F_\delta(u)=(v(L),q(L),\phi(L)-\delta)$. The first two columns of $D_u F_\delta$ solve the actual variational system, with initial data $(0,0,-1,0,0)$ and $(1,0,0,0,0)$ respectively. A column $(K,V,P,Q,A)$ satisfies

$$
K'=V,\qquad V'=-3k^2K/2-P,\qquad P'=-Kq-kQ,\qquad Q'=Kp+kP,\qquad A'=K.
$$

The duration column is the velocity $(-k^3/2-p,1+kp,k)$ at the endpoint. These three columns are independent of the target angle.

The [outward-rounded certificate](zero_branch_16_1.json) encloses the determinant at the box center near $-18.135307881216523$ and its whole-box range inside $[-26.965,-9.305]$. Use the rational preconditioner

$$
B=10^{-6}\begin{pmatrix}
384961 & -1678 & 282987\\
33941 & 259517 & -261526\\
-559993 & -870687 & 0
\end{pmatrix}.
$$

Interval integration gives $\sup\|I-BD_u F_\delta\|_\infty<0.558$ on the box. For all $|\delta|\le r$ it gives $\|BF_\delta(c)\|_\infty<0.282988r$. Thus $u\mapsto u-BF_\delta(u)$ is a contraction carrying the closed box into its interior. Its fixed point solves the shooting equations since $B$ is invertible. The implicit function theorem gives real-analytic dependence of the root on $\delta$ locally, and uniqueness makes these local choices agree.

The [replay script](certify_branch.py) uses 224-bit outward-rounded arithmetic, 384 steps of Taylor order 18 and componentwise Picard enclosures. Each Picard box strictly contains the initial interval enlarged by the allowed step times the whole-box range of the vector field. Taylor terms through degree 17 use the initial interval. The degree-18 remainder coefficient uses the box containing the full step. The only potentially sign-changing tubes have indices 190 through 194, numbered from zero. Throughout their union $v<-1.0937$. All earlier tubes have positive curvature and all later ones have negative curvature. This gives the simple crossing for every input in the box.

## Identification at zero angle

For the standard Bernoulli curve, choose the arclength origin at a positive maximum of its normalized curvature $w$. Then $w''=-2w^3$ and $(w')^2+w^4=1$. Dilate by $d=(15/2)^{1/4}$. The curvature becomes $k(s)=3w(s/d)/d$, and $k''=-2k^3/9$. Its support coordinates for the arclength equations above are

$$
p=-5k^3/18,\qquad q=5kk'/6.
$$

Differentiation gives $p'=-kq$ and $q'=1+kp$ using $k'^2=9/d^4-k^4/9$. The initial positive extremum has $p=-d$ and $v=q=0$. At the next negative extremum $v=q=0$ again. Antisymmetry of curvature about the intervening zero gives zero net turn. The distance between the two extrema is

$$
L=2d\int_0^1\frac{dw}{\sqrt{1-w^4}}=2d\,K(-1),
$$

where $K$ denotes the complete elliptic integral with its parameter convention. The independently rounded enclosures below lie strictly inside the shooting box. Wider decimal endpoints have been displayed for readability. The certificate contains the outward binary endpoints.

| Quantity | Lower bound | Upper bound |
|---|---:|---:|
| $d$ | 1.65487545982343655251 | 1.65487545982343655252 |
| $3/d$ | 1.81282523841406088273 | 1.81282523841406088274 |
| $2dK(-1)$ | 4.33917870084268722443 | 4.33917870084268722444 |

Uniqueness therefore identifies the solution at zero angle with the Bernoulli half-arc. The initial curvature identities also appear in the [Bernoulli curvature study](../MeromorphicCurvature/BernoulliEllipticContinuation.md).

## Rational closure and primitivity

In this paragraph $p$ denotes an integer winding and $q$ a positive denominator. At each seam the curvature derivative and tangential support vanish. Reflection reverses arclength and the tangential support sign, preserves curvature and normal support, and reflects the tangent angle about its seam value. Uniqueness of the arclength equations therefore continues the physical curve smoothly across the seam. The two seam reflections compose to a rotation through $2\delta$. These are the reflection and closure identities used in the [axis-return construction](../../SolitonClassification/AxisReturnProfiles.lean).

For $\delta=p\pi/q$ the curve closes after $2q$ half-arcs, turns through $2\pi p$ and has $2q$ simple inflections. Its seams have nonzero curvature. Exactly $q$ crossings go from negative to positive curvature. Any covering multiplicity divides both the turning number and the number of positive crossings, since both repeat once per period of the primitive curve. Thus $\gcd(|p|,q)=1$ gives a primitive curve. For each fixed nonzero $p$, the denominators $q=n|p|+1$ eventually satisfy $|p|\pi/q\le r$. Their different inflection counts distinguish the curves up to Euclidean similarities and reparametrization.

## Reproducing the certificate

Use Python with python-flint 0.9.0. From the repository root run the following command. The script imports the checked-in [Taylor integrator](../TwoInflectionProfiles/certify.py) and records its SHA-256 digest.

```shell
python OpenProblems/SolitonClassification/Research/ZeroAngleBranch/certify_branch.py
```

Interval endpoints in the JSON are pairs $[m,e]$ representing the exact dyadic number $m2^e$. This release uses Arb to verify the numerical inequalities in the proof.
