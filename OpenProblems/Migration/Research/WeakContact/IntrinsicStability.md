# Positive-time stability of closed elastic flows from an initial bending-energy bound

Let $X_\alpha(t,u)$, $0\le\alpha\le1$, be a smooth family of regular closed planar free elastic flows on $0\le t\le T$, in the pure normal material gauge. Suppose every initial curve in the family has bending energy at most $e$. Write $Z_\alpha=\partial_\alpha X_\alpha\cdot N_\alpha$ and let
$$
 \mathcal P_0=\int_0^1\|Z_\alpha(0)\|_{L^2(ds_\alpha(0))}\,d\alpha.
$$
For every $0<t\le T$ there is an orientation-preserving diffeomorphism $\phi_t$ of the material parameter circle such that
$$
 \sup_u |X_1(t,\phi_t(u))-X_0(t,u)|
 \le t^{-1/8}\Phi(e t^{1/4})\,\mathcal P_0. \tag{1}
$$
Here $\Phi$ is a universal nondecreasing function specified below. This bounds the Hausdorff distance between the full immersed images and the difference of their extreme heights in every unit direction at the specified time. The energy ceiling applies to the whole initial connecting path. Formula (1) is a written theorem. Lean verifies the periodic integration underlying (4) below and the cited individual-flow estimates. The positive-time smoothing and finite-path comparison are proved here.

The family hypothesis is sufficient as stated. For a smooth path of smooth initial immersions one obtains smooth dependence on each regular compact reference time interval in a strictly parabolic tangential gauge. The scalar reparametrization equation then gives pure normal material gauges depending smoothly on the path parameter. The local statements along the path agree by uniqueness. [Compact material-coordinate argument](WeakContact.md) · [Mantegazza and Martinazzi, quasilinear parabolic equations on manifolds](https://arxiv.org/abs/1010.0733) · [Global existence for smooth closed initial curves, recalled in Miura and Wheeler, Theorem 1.1](https://arxiv.org/html/2404.12619v3#S1)

## Individual-flow input

Use arclength $s$, tangent $\mathbf T$, counterclockwise normal $N$, signed curvature $k$, length $L$, and
$$
 F=k_{ss}+k^3/2,\qquad X_t=-FN,\qquad E=\tfrac12\int k^2\,ds,\qquad D=\int F^2\,ds.
$$
All spatial norms and integrals below are on the single instantaneous arclength period. The energy law $E'=-D$ gives $E\le e$ and $\int_0^T D\le e$. The Fenchel inequality for a regular closed immersion and Cauchy–Schwarz give $L\ge2\pi^2/e$. The following bounds, with $M=\|k\|_\infty$ and $S=\|k_s\|_\infty$, hold at each slice:
$$
 M^4\le65536(ED)^{2/3},\qquad
 S^2\le16416(ED)^{2/3}+4E^{1/4}D^{3/4}. \tag{2}
$$
At positive time,
$$
 D'\le\big[2500000(ED)^{2/3}+32E^{1/4}D^{3/4}\big]D. \tag{3}
$$
These are the actual-flow lemmas `curvature_gradient_and_fourth_rate_bound` and `actual_force_dissipation_rate`, the latter with its nonnegative squared force-derivative term dropped. [Curvature and curvature-gradient bounds](../../../LengthGrowth/LengthGrowth/ActualFlow/ForceRateSlope.lean) · [Force dissipation rate](../../../LengthGrowth/LengthGrowth/ActualFlow/ActualForceDissipation.lean) · [Energy law and stress computation](../../../LengthGrowth/Research/ForcePersistence/ForceDissipationPersistence.md)

## The material normal variation

Fix one path parameter. Put $\partial_\alpha X=W\mathbf T+ZN$. For the normal variation $ZN$, the variation of curvature is $Z_{ss}+k^2Z$ and the variation of the arclength differentiation operator is $kZ\partial_s$. For general variation the corresponding formulas are $\delta k=Z_{ss}+k^2Z+Wk_s$ and $\delta\partial_s=(kZ-W_s)\partial_s$. Applying these formulas to $F$ gives
$$
 \partial_\alpha F=(\delta F)[Z]+WF_s,\qquad
 (\delta F)[Z]=Z_{ssss}+pZ_{ss}+p_s Z_s+q Z,
$$
where $p=5k^2/2$ and $q=3k_s^2+4kk_{ss}+3k^4/2$. In particular the tangential derivatives of $W$ cancel. Since $N_t=F_s\mathbf T$, differentiating $Z$ at a fixed material label gives $Z_t=-(\delta F)[Z]$. The measure and derivative satisfy $(ds)_t=kF\,ds$ and $[\partial_t,\partial_s]=-kF\partial_s$.

Define $a=7/4$ and $V=29k^4/16+k_s^2/2$. Periodic integration gives the exact identity
$$
 \tfrac12(\|Z\|_2^2)'=-\|Z_{ss}+a k^2 Z\|_2^2-\int k^2 Z_s^2\,ds+\int VZ^2\,ds. \tag{4}
$$
Indeed the left integrand before integration by parts is $-Z(\delta F)[Z]+kFZ^2/2$. Subtract the right integrand. The difference is the arclength derivative of $Z_sZ_{ss}-ZZ_{sss}+k^2ZZ_s-(7/2)kk_sZ^2$. All four terms have matching periodic traces. The Lean declaration `MigrationGeometry.NormalJacobi.integrated_square` implements this integral step.

## A uniform bound at time one

First set the target time equal to one, keeping $e$ as the initial energy ceiling in these units. All quantities defined in this section depend only on $e$ or are numerical constants.

Let $K(t)=\int_0^t\|V\|_\infty\,dr$ and $H=\exp(K_*)\|Z(0)\|_2$. By (2), Hölder and $\int_0^1D\le e$,
$$
 K(1)\le K_*:=126992\,e^{4/3}+2e,\qquad
 \int_0^1 M^4\,dr\le65536 e^{4/3}.
$$
For $Y=\exp(-K(t))Z$, equation (4) gives $\|Y(t)\|_2\le\|Z(0)\|_2$ and $\int_0^1\|Y_{ss}+ak^2Y\|_2^2\,dr\le\|Z(0)\|_2^2/2$. In particular $\sup\|Z(t)\|_2\le H$ and
$$
 \int_0^1\|Z_{ss}\|_2^2\,dr\le J H^2,\qquad
 J=1+2a^2\cdot65536 e^{4/3}.
$$
Choose $\tau\in[1/2,3/4]$ with $\|Z_{ss}(\tau)\|_2^2\le4JH^2$. Periodic integration gives $\|Z_s(\tau)\|_2^2\le\|Z(\tau)\|_2\|Z_{ss}(\tau)\|_2\le2\sqrt J\,H^2$. This time may differ across the family. The following propagation estimate holds up to the common target time one.

For each $t\in[1/2,1]$ choose $r\in[0,t]$ with $D(r)\le e/t\le2e$. Wherever $D\ge e^5$ we have $(eD)^{2/3}\le e^{1/4}D^{3/4}$, so (3) implies $(D^{1/4})'\le625008\,e^{1/4}D$. If $D(t)>e^5$, integrate from $r$ when the entire intervening interval lies above the threshold, and otherwise from its last crossing of $e^5$. Using $\int_0^t D\le e$ and including the subthreshold case gives
$$
 D(t)\le D_*:=\big[(2e)^{1/4}+625009\,e^{5/4}\big]^4.
$$
If an integration starts at zero, take a right limit using smoothness. Define the uniform bounds $M_*,S_*$ by taking the fourth root and square root of the respective right sides of (2) at $(E,D)=(e,D_*)$. Further,
$$
 \|k_s\|_2^2=\tfrac12\int k^4-\int kF\le eM_*^2+\sqrt{2eD_*}=:B_1^2,\qquad
 \|k_{ss}\|_2\le\sqrt{D_*}+\tfrac12 M_*^2\sqrt{2e}=:B_2,
$$
with $B_1\ge0$. It follows that $\|p\|_\infty\le P_0=5M_*^2/2$, $\|p_s\|_\infty\le P_1=5M_*S_*$ and
$$
 \|q\|_2\le Q=3S_*B_1+4M_*B_2+\tfrac32 M_*^3\sqrt{2e}.
$$
There is no upper bound on length among these inputs. For any smooth periodic scalar $u$, integration from some point where $u^2\le L^{-1}\|u\|_2^2$ gives
$$
 \|u\|_\infty^2\le L^{-1}\|u\|_2^2+2\|u\|_2\|u_s\|_2,\qquad
 \|u\|_\infty\le c(\|u\|_2+\|u_s\|_2),\quad
 c=1+\sqrt{e/(2\pi^2)}. \tag{5}
$$

On $[1/2,1]$ use the material commutator, integrate the $Z_t$ term by parts, and insert the variation equation. This yields
$$
 \tfrac12(\|Z_s\|_2^2)'=-\|Z_{sss}\|_2^2+
 \int(p Z_{ss}^2+p_s Z_s Z_{ss}+q Z Z_{ss})\,ds-\tfrac12\int kF Z_s^2\,ds. \tag{6}
$$
Write $x,b,r,w$ for the $L^2$ norms of $Z,Z_s,Z_{ss},Z_{sss}$ respectively. Set
$$
 B=P_0+P_1+c(Q+M_*\sqrt{D_*}),\qquad C=B+B^2/2 .
$$
In (6) the four terms after $-w^2$ are bounded above, respectively, by $P_0 r^2$, $P_1br$, $Qc(x+b)r$ and $\tfrac12 M_*\sqrt{D_*}\,bc(b+r)$. The last estimate uses $\|Z_s^2\|_2\le b\|Z_s\|_\infty$. Thus their sum is at most $B(x^2+b^2+r^2)$. By periodic integration $r^2\le bw$, so $Br^2\le w^2/2+B^2b^2/2$. Consequently
$$
 \tfrac12(b^2)'+\tfrac12 w^2\le C(H^2+b^2).
$$
Gronwall from $\tau$ to $1$ gives $b(1)\le \exp(C)\sqrt{1+2\sqrt J}\,H$. By (5) a valid nondecreasing function for the unit-time estimate is
$$
 \Phi(e)=c\,\exp(K_*)\big[1+\exp(C)\sqrt{1+2\sqrt J}\big]. \tag{7}
$$
The constants in (7) prioritize dependence on the initial energy alone. They can be large. For a specific validated interval one can use its sharper coefficient bounds in (4) and (6).

## Scaling, registration and migration

For a desired time $t>0$, apply the unit-time result to $\widetilde X(r,u)=\lambda X(r/\lambda^4,u)$, $\lambda=t^{-1/4}$. Its energy ceiling is $e/\lambda$, its variation is $\lambda Z$, and the initial $L^2$ norm of the variation is multiplied by $\lambda^{3/2}$. Thus, for every family member,
$$
 \|Z_\alpha(t)\|_\infty\le t^{-1/8}\Phi(e t^{1/4})\|Z_\alpha(0)\|_2.
$$
To integrate this bound, fix $t$ and solve on the parameter circle
$$
 \partial_\alpha\phi_{\alpha,t}
   =-\left(W_\alpha(t,\cdot)/|X_{\alpha,u}(t,\cdot)|\right)\circ\phi_{\alpha,t},
 \qquad \phi_{0,t}=\mathrm{id}.
$$
The time-$\alpha$ maps of this smooth vector field are orientation-preserving diffeomorphisms. Along the registered family the chain rule gives $\partial_\alpha(X_\alpha(t,\phi_{\alpha,t}))=(Z_\alpha N_\alpha)(t,\phi_{\alpha,t})$. Integration in $\alpha$ now proves (1) with $\phi_t=\phi_{1,t}$.

For a unit direction $v$ the map taking an image to $\min v\cdot X$ or $\max v\cdot X$ is $1$-Lipschitz in Hausdorff distance. Consequently a reference terminal height clearance exceeding the right side of (1) persists at exactly that time. If the separating line is determined by the initial image, its initial extreme-height change must also be included. In the perturbation $X_\alpha(0,u)=X(0,u)-\alpha\epsilon w(u)^N v$ of the contact argument, the initial cost satisfies $\mathcal P_0\le\epsilon\int_0^1\|w^N\|_{L^2(ds_\alpha(0))}\,d\alpha$. For fixed $N$ the initial length density and energy converge uniformly in $\alpha$ to the reference values as $\epsilon\downarrow0$. If $0\le w\le1$ and $\{w=1\}$ has measure zero, first choose $N$ large by dominated convergence, then choose $\epsilon$ small. The terminal loss in the gap is arbitrarily small compared with $\epsilon$, for the same target time. The argument requires the reference contact described in the companion theorem. [Weak contact and strict migration](WeakContact.md)
