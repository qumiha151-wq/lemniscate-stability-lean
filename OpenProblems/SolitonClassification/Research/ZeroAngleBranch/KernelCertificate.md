# Returning half-arcs near zero tangent rotation

Let \(u=(d,k_0,L)\) record the initial distance from the center, initial signed curvature and half-arclength. For every \(|\theta|\leq 2^{-16}\) the physical shooting equations have exactly one solution in the closed sup-norm ball of radius \(2^{-16}\) about

\[
c=(1.6548754598234365,\;1.8128252384140608,\;4.3391787008426892).
\]

The selected parameters depend injectively on \(\theta\) and satisfy \(\|u_\theta-u_\phi\|_\infty\leq(19/20)|\theta-\phi|\). The actual shooting Jacobian is invertible everywhere in the closed ball. Every physical half-arc from these parameters has exactly one interior curvature zero. Its curvature derivative is strictly negative. The unique zero-angle root traces the classical Bernoulli lemniscate, and its half-arc midpoint coincides with the center of expansion.

## Proof checked by the Lean kernel

The state is \((k,v/8,p,q,b,\varphi)\). Here \(k\) is signed curvature, \(v=k'\), \(p\) and \(q\) are normal and tangential support, \(b=0\) and \(\varphi' = k\). The shooting residual is \((v(L),q(L),\varphi(L)-\theta)\). The fixed-point map sends \(u\) to \(u-BF_\theta(u)\), where \(B\) is a fixed rational matrix. On the entire parameter ball the operator norm of its derivative is at most \(7/10\). At the center its displacement is at most \(3\cdot 2^{-16}/10\). Banach's fixed-point theorem and injectivity of \(B\) give existence and uniqueness for every target in the interval. The three Jacobian columns comprise two derivatives in the initial data and the physical velocity at the moving endpoint.

The point-center trajectory uses 556 steps. For the whole parameter ball, 555 fixed steps propagate the state and its two initial-data derivatives. One final step allows the duration to vary. At each step the kernel checks the integer Taylor bounds against an ordinary differential equation for the true flow inside the domain where the clipped and original polynomial fields agree. The same state bounds certify a positive-curvature initial segment, a middle segment with negative curvature derivative and a negative-curvature terminal segment.

For the zero target, reversing a half-arc and rotating it by \(\pi\) produces the seed \((p(L),-k(L),L)\). The point-center enclosure puts the true zero-target parameters within \(10^{-9}\) of \(c\). The operator norm of the full endpoint differential is at most \(750\) throughout the box. Together these bounds put the reversed seed back inside the uniqueness ball. At the midpoint both support coordinates therefore vanish, which gives the asserted equality in both physical Cartesian coordinates.

## The exact zero-angle shape

Write \(d=(15/2)^{1/4}\) and \(A(u)=\int_0^u(1+\cos^2 v)^{-1/2}\,dv\). The kernel identifies the zero-angle parameters exactly as

\[
\bigl(d,\;3/d,\;d[A(3\pi/2)-A(\pi/2)]\bigr).
\]

For each real arclength \(s\), let \(u\) be the unique angle satisfying \(A(u)=A(\pi/2)+s/d\). In the physical coordinates of the shooting problem the [Cartesian identity](../../SolitonClassification/ZeroAngleBernoulli.lean) is

\[
X(s)+iY(s)=-id\frac{\sin u}{1+i\cos u}.
\]

The proof constructs this full explicit trajectory with \(k(0)=3/d\), applies the certified moving-endpoint bound to find a stationary curvature value inside the time interval, and proves that stationarity forces both remaining shooting conditions. Uniqueness then identifies the root. The squared radius is \(5k(s)^2/6\), and its maximum is \(d^2\), attained at \(s=0\).

The project entry imports [the formal conclusions](../../SolitonClassification/ZeroAngleVerified.lean). The [audit record](ZeroAngleKernelVerification.json) identifies the checked sources, direct imports and compiled objects. From the classification project directory, the command \(\texttt{lake build SolitonClassification.ZeroAngleVerified}\) checks this branch. The [interval proof and Bernoulli formulas](ZeroAngleBranch.md) provide an independent computational verification based on Arb ball arithmetic.
