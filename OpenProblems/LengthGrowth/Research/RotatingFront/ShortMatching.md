# Terminal matching for the 64-segment proof in Lean

The [two-column shooting proof](ShortShooting.md) works on a square of
radius $R=3\cdot10^{-8}$. The theorem
[Short.profile_of_sharp](../../LengthGrowth/ActualFlow/ShortProfile.lean)
constructs a profile on the entire real line from a finite solution family
and a spectral bound. Its conclusion `Short.Realized` identifies the
selected member on $[0,48]$, fixes the central values and parity, and gives
$$
 \left\|(k-1,p,F-1/2,G+\omega)(48+t)\right\|_\infty
      \le 1.2\cdot10^{-5}e^{-t/5}\qquad(t\ge0).
$$

## What the terminal argument proves

1. [ShortEndpoint](../../LengthGrowth/ActualFlow/ShortEndpoint.lean)
   takes the four-coordinate nominal offset, the two columns of the
   five-state variation, and an error with exactly four coordinates.
   It verifies the changed terminal frequency and offset bounds. The
   fifth variation enters the fourth offset coordinate through `extract`.
2. [ShortSquare](../../LengthGrowth/ActualFlow/ShortSquare.lean)
   proves that the two-dimensional shooting map sends the square into
   itself and has Lipschitz constant at most $1/5$ once the graph
   estimates hold. The fixed point gives the exact plane equation.
3. [ShortKernel](../../LengthGrowth/ActualFlow/ShortKernel.lean)
   uses the original [half-line response](../../LengthGrowth/ActualFlow/TailKernel.lean)
   with the sharper spectral hypothesis. In the weighted norm with
   multiplier $e^{t/5}$ the past integral costs at most 36, and the
   future integral at most 12.
4. [ShortReaction](../../LengthGrowth/ActualFlow/ShortReaction.lean)
   verifies the bounds for the polynomial nonlinearity on the enlarged
   tube. [ShortFixed](../../LengthGrowth/ActualFlow/ShortFixed.lean)
   solves the nonlinear integral equation by contraction and proves
   the strong ODE, including its derivative at zero.
5. [ShortGraph](../../LengthGrowth/ActualFlow/ShortGraph.lean)
   bounds the unstable correction by $3.5\cdot10^{-9}$ and its Lipschitz
   constant in the shooting parameters by $1/100$. Multiplication by
   $R$ gives the scaled seminorm $3\cdot10^{-10}$ in the manuscript.
   The correction is annihilated by the stable projection. This fact and
   the fixed point equation give exact agreement at the join.
6. [ShortGlue](../../LengthGrowth/ActualFlow/ShortGlue.lean)
   joins at physical arclength 48 and extends by reflection.
   [ShortProfile](../../LengthGrowth/ActualFlow/ShortProfile.lean)
   verifies the four-coordinate matrix tolerance $10^{-3}$ using
   [TailDyadic](../../LengthGrowth/ActualFlow/TailDyadic.lean).
   It then assembles the full conditional statement.

## Remaining inputs at this stage

* `Endpoint` and `FiniteArc` require actual finite solutions for the
  whole parameter square, the end approximation with error at most
  $10^{-9}$ and ordinary Lipschitz constant at most $1/30$, and the
  finite matrix and offset bounds. The [rational checker](short_shoot.py)
  and Sections 3–4 of [the proof](ShortShooting.md) supply the external
  argument. The Lean modules here do not execute that checker.
* The linear evolution must have the prescribed generator and stable
  kernel. The strengthened bounds in `Sharp` are
  $3e^{-17t/60}$ for the forward stable evolution and $3e^{-t/4}$ for
  the backward unstable evolution. Both follow analytically from
  Section 2 of the proof. They are explicit hypotheses in this theorem.

This package concerns the profile. The moving-domain construction of the
closed flow and the finite sign tests are separate steps.
[Audit record](ShortMatchingVerification.json) · [Scope](Verification.md)
