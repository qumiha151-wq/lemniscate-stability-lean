# Strict migration under a positive length penalty

[LaTeX proof](PenaltyTransfer.tex) · [Physical transfer](../../PenalizedMigration/EnergyGlobal.lean) · [Kernel audit](EnergyVerification.json) · [Explicit small penalty](../ExplicitPenalty/README.md)

Let a smooth immersed closed free elastic flow start strictly above a horizontal line and lie strictly below it at a positive time. The same initial data work for every sufficiently small positive length penalty. Consequently every prescribed positive penalty admits some strictly migrating immersion. This argument allows every turning number and needs only the free crossing as its migration input.

The reference existence result for smooth closed curves is [Mantegazza, Pluda and Pozzetta, Theorem 5.9](https://arxiv.org/pdf/2009.12870#page=56). Its law has twice our bending coefficient and length coefficient one. Dividing the velocity by two gives our convention at penalty $1/2$. For penalty $\mu>0$ use scale $b=(2\mu)^{-1/2}$ and start the old problem at the desired initial immersion divided by $b$.

## An angular comparison

Make the material arclength divided by total length $L$ the spatial coordinate $x$ of period one. This is an increasing change of label even for a self-intersecting immersion. Set $d\tau=L^{-4}dt$, write $q$ for a continuous lift of the tangent angle, $u=q_x$, $v=u_x$, $M=\mu L^2$, and denote integration over $[0,1]$ by angle brackets. With $N$ the left normal and $T$ the unit tangent,

$$
 X_\tau=L(FN+aT),\quad F=-v_x-u^3/2+Mu,\quad
 L_\tau/L=a_x-uF,\quad q_\tau=F_x+ua .
$$

The last two equations follow by differentiating $X_x=LT$. Shift $x$ by a time-dependent phase $\beta$ satisfying $\beta'=-(a+uv)(\tau,\beta)$ in the old gauge, with $\beta(0)=0$. This gives $a(0)=-u(0)v(0)$ in the shifted gauge. The smooth periodic coefficients give a solution on each finite slab. In the new coordinates let

$$
 g=v^2-\tfrac12u^4+Mu^2,\qquad P(x)=\int_0^x g\,dz-x\langle g\rangle.
$$

The identities $uF=g-(uv)_x$ and periodicity give

$$
 L_\tau=-L\langle g\rangle,\qquad a=-uv+P,\qquad
 q_\tau=-q_{xxxx}+\mathcal N,\qquad
 \mathcal N=(M-\tfrac52u^2)v+uP.
$$

Write $c=\langle y\rangle$. In the vertical velocity, the spatial derivative of $-v\cos q+(M-u^2)\sin q$ integrates to zero. Thus

$$
 c_\tau=L\langle\tfrac12 u^3\cos q+P\sin q\rangle,\qquad
 y=c+J-\langle J\rangle,\qquad J(x)=L\int_0^x\sin q\,dz.
$$

Compare the perturbed solution with the free solution at the same $\tau$. Write $\Delta$ for the difference and $w=\Delta q$, which is periodic since the turns agree. Put

$$
 r^2=\mathcal E=\mu^2+(\Delta L)^2+(\Delta c)^2+\langle w\rangle^2+\|\Delta v\|_2^2 .
$$

Bound the free length, $|u_0|$ and $|v_0|$ by $R$ on the closed reference slab. As long as $r\le1$, the mean of $w_x$ is zero, so $\|w_x\|_\infty\le r$ and $\|w\|_\infty\le2r$. The only quadratic dependence on $v$ is under an integral. Specifically,

$$
 \|v^2-v_0^2\|_1\le 2Rr+r^2,\qquad
 \|\Delta P\|_\infty\le2\|\Delta g\|_1\le C_R r.
$$

Splitting the coefficient times $v$ in the angle equation gives

$$
 \|\Delta\mathcal N\|_2+|\Delta L_\tau|+|\Delta c_\tau|+
 \|\Delta y\|_\infty\le C_R r .
$$

There is no assumption on the supremum of the perturbed second derivative. Two integrations by parts give

$$
 \tfrac12 \partial_\tau\|w_{xx}\|_2^2
   =\langle w_{xxxx}(-w_{xxxx}+\Delta\mathcal N)\rangle
   \le\tfrac14\|\Delta\mathcal N\|_2^2.
$$

Since $\langle w\rangle_\tau=\langle\Delta\mathcal N\rangle$, we have $\mathcal E'\le K_R\mathcal E$ in the unit ball. Choose $0<\sigma\le1$ with $C_R\sigma$ smaller than the free terminal gap at $\tau_*$. For the same launch data, $\mathcal E(0)=\mu^2$. The barrier

$$
 \mathcal E(\tau)\le\sigma^2\exp((K_R+1)(\tau-\tau_*))
$$

holds if it holds at zero, by strict derivative comparison at contact. In particular the whole perturbed image is below the line at the target native time. This step contains no trajectory tables.

## Return to the physical equation

Write $E_\mu=\frac12\int k^2\,ds+\mu L$. The physical dissipation identity is $E_\mu'=-\int(-k_{ss}-k^3/2+\mu k)^2\,ds$. Hence $L\le E_\mu(0)/\mu$ for each fixed $\mu>0$ and every $\tau_*>0$ is reached by physical time $\tau_* (E_\mu(0)/\mu)^4$. Observation times may differ across the two flows. Now $bX_\mu(t/b^4)$ has penalty $\mu/b^2$, giving the prescribed coefficient $\lambda>0$ for $b=\sqrt{\mu/\lambda}$ and preserving strict signs.

## What the Lean project checks

* [Uniform-label kinematics](../../PenalizedMigration/EnergyEvolution.lean) and [flux cancellation](../../PenalizedMigration/EnergyGauge.lean) give the scalar equations from the stated jets and normalized velocity identities.
* [Spatial bounds](../../PenalizedMigration/EnergyRemainder.lean), [time differentiation](../../PenalizedMigration/EnergyTime.lean), [integration by parts](../../PenalizedMigration/EnergyWeak.lean) and [the barrier](../../PenalizedMigration/EnergyBarrier.lean) yield [persistence](../../PenalizedMigration/EnergyPersistence.lean). The kernel proof uses a weaker sufficient Young bound in the dissipation estimate. It chooses the threshold before quantifying over the perturbations.
* [Dissipation and the clock](../../PenalizedMigration/EnergyDissipation.lean) follow from the physical equation. The final [physical transfer](../../PenalizedMigration/EnergyGlobal.lean) uses [height reconstruction and dilation](../../PenalizedMigration/EnergyTransfer.lean).
* The formal inputs still include a free crossing in this gauge and global physical solutions with regular uniform representatives on finite time intervals. Their construction above, including smooth extension of the jets at time endpoints, is outside this Lean theorem. No convergence in the penalty parameter is assumed. The free [computer-assisted example](../../../Migration/Research/UnforcedFlow/CertifiedMigration.md) is separate. The older explicit proof gives a usable numerical penalty for that particular curve.

The new declarations have prefix `PenalizedMigration.AngleEnergy`. Build from the PenalizedMigration project with `lake build`. Run the [audit](EnergyAudit.lean) from the same directory with `lake env lean Research/AngleEnergy/EnergyAudit.lean`. The scope is the new namespace, including the dependencies of each declaration through kernel axiom collection.
