# A centered inflection at low bending forces the Bernoulli lemniscate

The [analytic centered theorem](../BernoulliComparison/AnalyticRotation.md) now proves the classification without shooting. The independent computer-assisted argument below is retained for comparison and reproducibility.

Let $X$ be a smooth closed plane free-elastic similarity profile and $U=L\int k^2\,ds\le36\pi$. If some inflection of $X$ lies at the similarity center, then the angular coefficient vanishes and $X$ is a once-covered Bernoulli lemniscate. The assertion includes all angular coefficients and assumes no curvature-force sign condition. A scalar center slope and a normalized pitch are the two parameters of the exhaustive return calculation.

**Every closed similarity profile in this energy range whose image admits a nonidentity rotation is a once-covered circle or a once-covered Bernoulli lemniscate.** Indeed, every noncircular profile in the range has zero turning number. The earlier crossing theorem shows that any such image rotation is a half turn about the unique crossing. It fixes the similarity center, so these two centers coincide, and the crossing parameters are inflections. Consequently, any different least-energy noncircular candidate has trivial rotation symmetry. It can have at most one mirror axis. The remaining asymmetric candidates and those with a single mirror have yet to be classified. [Once-turn exclusion](../LowBending/OneTurnThreshold.md) · [Rotation group and centered inflections](../LowBending/LeastProfileGeometry.md)

## Normalized geometry

Choose the center as the origin, scale the positive dilation coefficient to one, and mark the inflection at $s=0$. A plane reflection allows $v(0)=v_0\ge0$ while retaining both pitch signs. In the variables $v=k_s$, $P=X\cdot N$, $Q=X\cdot T$, and $b=$ angular coefficient divided by dilation coefficient, the physical equation is

$$
k'=v,\quad v'=-k^3/2-P-bQ,\quad P'=-kQ,\quad Q'=1+kP,\qquad F=-P-bQ .
$$

The initial state is $(0,v_0,0,0)$. Arclength reversal and central inversion give $X(-s)=-X(s)$ by ODE uniqueness, at every pitch. Thus $d=L/2$ is another centered inflection. The total turning is zero, and the half-period bending $B=\int_0^d k^2$ satisfies $28<dB=U/4\le9\pi$. [Physical half turn](../../SolitonClassification/DoubleForceCenter.lean) · [Zero-turn lower bound](../LowBending/ZeroTurnCalibration.md)

Write $W=(k^2/2)T+vN$, so $W'=FN$. Integration of $(W\cdot JX)'=v+FQ$ between the two centered inflections gives $\int FQ=0$. Integrating $(W\cdot X)'=k^2/2+FP$ and $(Q-bP)'=1-kF$ gives the other identities

$$
\int F^2=B/2,\qquad \int kF=d,\qquad \int P^2=B/2+b^2\int Q^2.
$$

In particular, $\int F^2\le\int P^2\le d^3/12$, since $|P(s)|\le\min(s,d-s)$. The argument from the pure case applies unchanged: $2d^2\le B^2$ and $|v_0|\le B^2/4+\sqrt{dB/2}$. [Lean moment identities for arbitrary pitch](../../SolitonClassification/CenteredRotatingStress.lean) · [Derivation of the slope bound](CenteredShooting.md)

Near $s=0$, the unit tangent satisfies $\|T(s)-T(u)\|^2\le(s-u)B$ for $0\le u\le s\le d$, by Cauchy–Schwarz. Therefore

$$
Q(s)=\int_0^s T(u)\cdot T(s)\,du\ge s-Bs^2/4.
$$

The endpoint $d$ gives the same bound for $-Q(d-s)$. Since $dB>28$, the two segments of length $4/B$ are disjoint. Squaring and integrating the positive quadratic on each gives $\int Q^2\ge64/(15B^3)$. These inequalities imply the compact bounds

$$
7/2<d<9/2,\qquad B<81/10,\qquad 0\le v_0<21,\qquad |b|<22.
$$

The Lean scalar theorem proves these four absolute bounds from the half-period moment and geometric estimates. The tangent-endpoint estimate just given is a written step. [Parameter bounds](../../SolitonClassification/CenteredParameterBounds.lean)

## Exhaustion at every pitch

The exact integer computation covers $[0,21]\times[-22,22]$ by 11,240 closed parameter rectangles. Except on

$$
J=[1100,1144]/1024\times[-8,8]/1024
$$

there is no admissible common zero of $(k,P,Q)$ during the half-period range. The time mesh starts at zero with spacing $1/128$ and ends at $9/2$. Every time cell starting with index at least 447 excludes zero in at least one of the three components, or an earlier node has excluded all future eligible returns. The early exclusions use one of three necessary conditions:

* accumulated $\int k^2\le81/10$;
* accumulated $\int F^2\le81/20$;
* at node $s_j$, $|P(s_j)|,|Q(s_j)|\le9/2-s_j$ if the curve is to reach its center by time $9/2$.

The last test is applied after testing the current time cell. The energy tests use integrals already accumulated at its left endpoint. Curvature may change sign anywhere before a prospective return. [Integer verifier](rotation.c) · [Replay results](rotation_receipt.json)

On $J$ the same exclusions hold outside $I=[552,560]/128$. On $I$ we have $k_s=v<0$, and the endpoint values of $k$ have opposite strict signs. The unique zero $s=t(v_0,b)$ is therefore smooth in the parameters, including local extensions across the boundary of $J$. Let $G=(P,Q)$ evaluated at this zero. Since $P_s=0$, $Q_s=1$ there, the two derivatives of the return map with respect to either parameter $\xi$ are

$$
G_{1,\xi}=P_\xi,\qquad G_{2,\xi}=Q_\xi-k_\xi/v .
$$

The parameter variation enclosures verify the following signs everywhere on the whole convex rectangle:

$$
\begin{pmatrix}G_{1,v_0}&G_{1,b}\\ G_{2,v_0}&G_{2,b}\end{pmatrix}
\quad\text{has signs}\quad
\begin{pmatrix}-&+\\+&+\end{pmatrix}.
$$

Two distinct parameter pairs cannot both solve $G=0$. If their coordinate increments have the same weak sign, integrate the derivative of $G_2$ along their joining segment. If they have opposite weak signs, use $G_1$. One strictly signed term survives in either case. The normalized Bernoulli solution with $(v_0,b)=(\sqrt{6/5},0)$ supplies the unique root. The exact support equations then determine the original parametrized curve up to rigid motion. A separate Lean theorem at arbitrary dilation and energy gives the global Bernoulli cover directly from a centered pure inflection with slope squared equal to $6a/5$. The cap permits only one traversal. [Bernoulli center-slope theorem](../../SolitonClassification/CenteredBernoulliMarker.lean)

## Error estimates and verification scope

The verifier follows the [one-parameter residual proof](CenteredShooting.md) with trial state $C(u)+\sigma D(u)+\eta H(u)$, $u=128(s-s_j)\in[0,1]$, and $(\sigma,\eta)\in[-1,1]^2$. The initial slope is its midpoint plus its half-width times $\sigma$. The pitch is its midpoint plus its half-width times $\eta$. The two first variations are multiplied by their respective positive parameter half-widths. The weighted Euclidean norm uses $(k,v/2,wP,wQ)$, with $w=2$ in boxes whose maximum absolute pitch exceeds 8 and $w=1$ otherwise.

The absolute row sums of the symmetric Jacobian use the five independent edges $1-3k^2/8$, $-wQ/2$, $wP/2$, $-1/(4w)$ and $-b/(4w)$ in the $kv,kP,kQ,vP,vQ$ positions. The $P,Q$ interaction cancels. For an exact difference of two physical states, the same formula uses midpoint $P,Q$ and the segment average of $k^2$. [Exact field identity and row bounds](../../SolitonClassification/ShootingLogNorm.lean)

The coefficient arithmetic uses signed 128-bit products and fixed-point integers with 44 fractional bits. Each degree-eight polynomial pair is replaced by a center polynomial and two independent affine coefficient polynomials, with exact endpoint sums preparing the next time cell. Each stored product coefficient has truncation error below one unit. The guarded low-degree residual allowance is 1,152 units per component and per affine mode, covering at most $1+\cdots+8$ units from derivative-coefficient truncation plus the nested polynomial product and scalar multiplication errors from the field divided by 128. Higher degrees of these three modes are explicitly summed. For the remaining nonlinear modes let $d_i=\|D_i\|_1+\|H_i\|_1$, where the polynomial coefficient norm bounds values throughout a time cell, and let $w_b$ be the pitch half-width. Before the factor $1/128$, the additional component bounds are

$$
0,\quad \tfrac12 d_k^2(3\|C_k\|_1+d_k)+w_b d_Q,\quad d_kd_Q,\quad d_kd_P .
$$

For a weighted residual bound $R$ and a logarithmic norm bound $\mu$ on a trial tube, the updated error over the entire normalized step is at most $(E_{\rm old}+R)/(1-\mu/128)$. The Lean estimate applies to the squared error and remains valid at zero error. Its proof smooths the square root and bounds the maximum over the full time interval. A strict containment check closes the tube argument. [Full-step estimate](../../SolitonClassification/ShootingStepEnvelope.lean)

The central calculation propagates the two derivative errors separately. With $e_i$ enclosing the true component's deviation from $C_i$ and $Z$ either affine coefficient polynomial, the extra forcing beyond the homogeneous variational equation has the following component bounds before time scaling.

$$
0,\quad
\tfrac32e_k(2\|C_k\|_1+e_k)\|Z_k\|_1+w_b\|Z_Q\|_1+\delta w_b e_Q,\quad
e_Q\|Z_k\|_1+e_k\|Z_Q\|_1,\quad
e_P\|Z_k\|_1+e_k\|Z_P\|_1 .
$$

Here $\delta=1$ for the pitch variation and zero for the initial-slope variation. The extra term for the pitch accounts for the inhomogeneous $-w_b Q$ in its velocity equation.

The marker identification, rotating half-period moments, scalar compact-range deduction, symmetric-field energy estimate and full-step error bound have Lean proofs. The 11,240-box coverage and the application of the continuous residual enclosures use the external integer verifier. The full-run replay compares two compiler optimization settings with signed-overflow trapping. [Replay script](rotation_replay.py) · [Complete receipt](rotation_receipt.json)
