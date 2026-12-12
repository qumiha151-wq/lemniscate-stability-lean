# From a finite table to the full rotating profile

[Part I](RotatingFront.md) constructs a solution on the whole real line. Here the existence argument for that profile is reduced in Lean to estimates on nominal data. The [original checker](check_front.py) and the [exact Green checker](exact_green.py) both use [front_data.py](front_data.py). These numerical evaluations remain external to Lean.

The theorem [profile_of_table](../../LengthGrowth/ActualFlow/RotatingCertificate.lean) takes a single input of type [FrontTable](../../LengthGrowth/ActualFlow/RotatingTable.lean), the specialization of Table to 896 intervals and a fixed dyadic frequency and boundary matrix. It produces a global profile satisfying
$$
 k'=p,\quad p'=F-k^3/2,\quad F'=kG+\omega,\quad G'=1/2-kF,
$$
with $k(0)=F(0)=G(0)=0$, odd $k,F,G$, even $p$ and
$$
 -2.377542<p(0)<-2.377541,\qquad 0.115035<\omega<0.115036.
$$
The theorem also controls the discrepancy from the nominal polynomials on each interval and gives
$$
 \|(k-1,p,F-1/2,G+\omega)(s)\|_\infty
       \le 2\cdot10^{-10} e^{-(s-112)/8},\qquad s\ge112 .
$$
By parity this determines the other end too. With the additional sign tests, [three_zeros](../../LengthGrowth/ActualFlow/RotatingZeros.lean) locates **all three** zeros at $-r,0,r$ with $20/8<r<21/8$ and proves that all are simple. This count is for the full rotating profile. The passage to a closed evolving curve with six simple inflections uses further analysis in [Parts II and III](LogarithmicGrowth.tex).

## A contraction on each interval and one on the nodes

The five components are $(k,p,F,G,\omega)$. Write $f$ for the five-state field divided by eight, so each interval has unit duration. Let $q,V$ be the nominal trajectory and variation matrix there. Given an initial change $u$, write the true solution as
$$
 y(t)=q(t)+V(t)u+(1+4t^2)v(t).
$$
The weight $P(t)=1+4t^2$ satisfies $\int_0^t P\le P(t)/2$ on the unit interval. Integration followed by division by $P(t)$ thus turns the entire interval into one contraction. There is no need to enclose a separate solution for each initial change. [RotatingVolterra](../../LengthGrowth/ActualFlow/RotatingVolterra.lean) proves the weighted estimate. [RotatingSlab](../../LengthGrowth/ActualFlow/RotatingSlab.lean) and [RotatingExactStep](../../LengthGrowth/ActualFlow/RotatingExactStep.lean) prove existence and comparison. The contraction factor in $v$ is at most $3/4$. For $\|u\|\le10^{-13}$ the nonlinear remainder at the right endpoint has size at most $5\cdot10^{-22}$ and Lipschitz constant at most $3\cdot10^{-9}$ in $u$.

The second contraction acts on the entire array of node changes. The boundary correction has Lipschitz constant at most $1/50$. The terminal columns have norm at most 30 and each forcing column at most 10000. Hence the total Lipschitz constant is bounded by
$$
   30/50+896\cdot10000\cdot3\cdot10^{-9}=0.62688.
$$
[RotatingColumns](../../LengthGrowth/ActualFlow/RotatingColumns.lean) and [RotatingTerminal](../../LengthGrowth/ActualFlow/RotatingTerminal.lean) prove this fixed point argument. [RotatingGlue](../../LengthGrowth/ActualFlow/RotatingGlue.lean) and [RotatingMesh](../../LengthGrowth/ActualFlow/RotatingMesh.lean) prove that derivatives agree across every junction. This approach also avoids a separate finite-dimensional topological existence theorem.

## The infinite interval

The terminal state is expressed relative to the moving circle as $x=(k-1,p,F-1/2,G+\omega)$. The last entry includes the **perturbed** frequency. The linear system splits into two real planes. Their two-dimensional matrices have the form $\pm a\,\mathrm{Id}+J$ with $J^2$ a negative scalar multiple of the identity. This gives the evolution and exponential bounds directly with sines and cosines. [TailSpectral](../../LengthGrowth/ActualFlow/TailSpectral.lean) constructs the planes for every nominal frequency in $[0.11,0.12]$. [TailDyadic](../../LengthGrowth/ActualFlow/TailDyadic.lean) isolates the algebraic root and proves the operator norm error of the prescribed boundary matrix is at most $10^{-30}$.

[TailKernel](../../LengthGrowth/ActualFlow/TailKernel.lean), [TailFixed](../../LengthGrowth/ActualFlow/TailFixed.lean) and [TailPolynomial](../../LengthGrowth/ActualFlow/TailPolynomial.lean) solve the nonlinear equation by contraction in a weighted space on the infinite interval. The graph correction is bounded by $13\cdot10^{-17}$ with Lipschitz constant at most $1/1000$. [RotatingEmbed](../../LengthGrowth/ActualFlow/RotatingEmbed.lean) and [RotatingShoot](../../LengthGrowth/ActualFlow/RotatingShoot.lean) turn that solution back into a trajectory of the five-state field and join it to the finite mesh. [RotatingMotion](../../LengthGrowth/ActualFlow/RotatingMotion.lean) restores physical arclength and extends by reflection.

## What the remaining input must certify

* [Nominal](../../LengthGrowth/ActualFlow/RotatingNominal.lean) includes differentiable data $q,V$ with continuous derivatives, $V(0)=I$, $\|V\|\le20$, $|k|\le12/5$, $|F|,|G|\le2$, and residual bounds $10^{-28}$ for the state and $10^{-12}$ for the variation. [RotatingTaylor](../../LengthGrowth/ActualFlow/RotatingTaylor.lean) supplies the derivative bound and nonlinear difference estimate from these boxes. The interface allows general functions. For the proposed polynomial data the identities and bounds reduce to finite algebra.
* The table must identify the initial state, match all endpoints, bound the final offset by $10^{-13}$ and the dyadic boundary residual by $2\cdot10^{-22}$, and supply exact linear Green columns with the stated bounds. [The compact Green argument](CompactGreen.md) supplies these columns in Lean from finite norm and determinant bounds. The [exact checker](exact_green.py) verifies them using integer arithmetic. Identification of the integer output with the nominal Lean functions and kernel verification of those specific numerical tests remain open.
* For the zero count, the nominal slope must have absolute value at most 3. At each left node either $|k|\ge1/2$ or $|p|\ge6/5$. At the right nodes $k<-1/20$ through step 19 and $k>1/20$ from step 20, counting from zero. [NodeSigns](../../LengthGrowth/ActualFlow/NodeSigns.lean) controls the entire open intervals as well as the endpoints.

[Audit record](MatchingVerification.json) · [Overall scope](Verification.md)
