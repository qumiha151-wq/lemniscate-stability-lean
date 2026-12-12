# A centered inflection determines the low-energy pure expander

The [analytic centered theorem](../BernoulliComparison/AnalyticRotation.md) now proves the classification without shooting. The independent computer-assisted argument below is retained for comparison and reproducibility.

Write $U=L\int k^2\,ds$ and $F=k_{ss}+k^3/2$. A closed pure dilator with $U\le36\pi$ that has an inflection at its dilation center is a once-covered Bernoulli lemniscate. This conclusion permits arbitrary curvature signs between the two visits to the center.

It follows that **every closed similarity profile with $U\le36\pi$ and $kF\ge0$ throughout one band $|k|<\varepsilon$, $\varepsilon>0$, is a once-covered circle or a once-covered Bernoulli lemniscate**. Indeed, the Lean classification under this sign hypothesis gives a centered circle or a pure dilator with a centered inflection. A circle of covering degree $m$ has $U=4m^2\pi^2$. Both displayed shapes satisfy the sign hypothesis, with $F=5k^3/18$ on Bernoulli. Thus any other candidate for the least noncircular profile has a strictly shortening open arc in every such band. Its exclusion remains open. [Classification under the sign hypothesis](../LowBending/AlignedTurning.md) · [Cubic-force Bernoulli identification](../../SolitonClassification/BernoulliPhysicalCover.lean)

**The same cap classifies the closed profiles with two distinct mirror axes as circles or Bernoulli.** More generally, a noncircular pure dilator below or at the cap with any nonidentity rotation symmetry of its image is Bernoulli. To see this, the written once-turn threshold $4\pi^2+74>36\pi$ excludes noncircular profiles of absolute turning one, and Cauchy–Schwarz excludes larger absolute turning. For a zero-turn curve in this range the unique crossing is transverse, and the nonidentity rotation must be a half turn about the crossing, with both preimages inflections. Its center agrees with the dilation center by uniqueness of the similarity generator at fixed dilation. A reflection of a noncircle forces $b=0$: it would otherwise give a second generator with coefficient $-b$ at the same dilation, and the difference is a nonzero infinitesimal rotation tangent everywhere to the curve, forcing its image onto a circle. Two distinct mirror axes cannot be parallel since their composition would give a translation preserving a bounded image; together they yield the required nonidentity rotation. [Once-turn threshold](../LowBending/OneTurnThreshold.md) · [Rotation group and center](../LowBending/LeastProfileGeometry.md)

The computer-assisted argument below uses exact fixed-point arithmetic. The centered symmetry, the stress identities and the previously established zero-turn energy bound have Lean proofs. The numerical exclusions and the integration error estimates presented here use an external verifier. [Lean stress identities](../../SolitonClassification/CenteredLeafStress.lean) · [Integer verifier](enclose.c) · [Replay receipt](receipt.json)

## Bounds on every admissible half-period

Translate the center to zero and scale to dilation coefficient one. Set $v=k_s$, $P=X\cdot N$, $Q=X\cdot T$. Then $F=-P$ and

$$
(k,v,P,Q)'=(v,-k^3/2-P,-kQ,1+kP).
$$

Choose the centered inflection as the origin of arclength. Its curvature slope is nonzero, since the same initial data with $v=0$ would give the nonperiodic straight-line solution. A reflection of the plane permits $v(0)=v_0>0$. The initial state is $(0,v_0,0,0)$. ODE uniqueness gives $X(-s)=-X(s)$ and $k(-s)=-k(s)$. Periodicity implies $X(d)=0$, $k(d)=0$ at $d=L/2$, and zero total turning. The two halves carry equal energy. Write $B=\int_0^d k^2\,ds$, so $4dB=U$. [Physical half-turn theorem](../../SolitonClassification/DoubleForceCenter.lean) · [Centered inflection](../../SolitonClassification/CenterForceJets.lean)

The stress vector $W=(k^2/2)T+vN$ satisfies $W'=FN$. On $[0,d]$ integration of $Q'=1-kF$ and $(X\cdot W)'=k^2/2-F^2$ gives

$$
\int kF=d,\qquad \int F^2=B/2.
$$

Cauchy–Schwarz gives $d\le B/\sqrt2$. Since $|F(s)|\le|X(s)|\le\min(s,d-s)$, integration also gives $B\le d^3/6$. The previously verified zero-turn inequality and the assumed upper cap give $28<dB\le9\pi$. Consequently $7/2<d<9/2$ and $B<81/10$. [Zero-turn energy bound](../LowBending/ZeroTurnCalibration.md)

Put $M=\max_{[0,d]} |k|$. Integration by parts at the two curvature zeros gives $\int v^2=\frac12\int k^4-d\le M^2B/2$. The total variation of $k^2$ is at least $2M^2$, hence $M^2\le\int|kv|\le\sqrt{B\int v^2}$, and $M^2\le B^2/2$. At a maximizer of $|k|$ we have $v=0$. Integrating $W'=FN$ from the initial inflection to such a point gives

$$
v_0\le M^2/2+\int |F|\le B^2/4+\sqrt{dB/2}<21.
$$

The verifier therefore covers every admissible normalized initial slope. For each slope it examines all candidate returns in the half-period range, including those after intermediate sign changes.

## Certified shooting

The real solution is unique for its initial state. Starting with $v_0\in[0,21]$, the verifier covers the full interval with 2,705 closed rational subintervals. For $v_0$ outside $J=[1118,1125]/1024$ it proves that the three equations $k(d)=P(d)=Q(d)=0$ have no admissible common root. At each time interval starting with mesh index at least 447, at least one component excludes zero unless the already accumulated lower bound on $\int_0^s k^2$ at its left endpoint exceeds $81/10$. The spacing is $1/128$ and the last right endpoint is $9/2$. Exceeding the energy bound excludes only future instants.

For $v_0\in J$ the same exclusions apply outside $[552,560]/128$. At the two endpoints of this time window $k$ is strictly positive and strictly negative, respectively. Throughout the window the enclosure gives $k_s=v<0$ and $\partial_{v_0}P<0$. Thus every slope in $J$ has a unique simple curvature return $s=t(v_0)$ in the window. The implicit function theorem and $P_s=-kQ$ give

$$
\frac{d}{dv_0}P(t(v_0),v_0)=\partial_{v_0}P(t(v_0),v_0)<0 .
$$

There is therefore at most one slope yielding a simultaneous centered return. The normalized Bernoulli curve supplies one: its centered curvature slope is $\sqrt{6/5}\in J$, its normalized energy is $36\pi$, and the slope and duration bounds just proved apply to its half-period. Since the initial four-state data determine both the support trajectory and the reconstructed plane immersion up to a rigid motion, this proves the theorem. The cap excludes extra traversals of Bernoulli. [Canonical Bernoulli data](../../SolitonClassification/CubicSupportClassification.lean) · [Arclength identification](../../SolitonClassification/BernoulliPhysicalCover.lean)

## Integer integration error bounds

Each trial arc uses $u=128(s-s_j)\in[0,1]$ and slope variable $\sigma\in[-1,1]$. A slope cell has midpoint $m$ and half-width $w>0$, so its physical normalized initial slope is $m+w\sigma$. For the four state components the trial function is $A(u,\sigma)=C(u)+\sigma D(u)$ with degree-eight dyadic polynomials. At time zero $C=(0,m,0,0)$ and $D=(0,w,0,0)$. Subsequent polynomial pairs start exactly at the sums of their predecessor's coefficients. All coefficients are stored as integers in units of $2^{-44}$. The Taylor recurrence chooses a trial polynomial. Its polynomial differential residual controls the true error.

In the Euclidean norm of $(k,v/2,P/2,Q/2)$ the four independent off-diagonal entries of the symmetric part of the Jacobian are $1-3k^2/8$, $-Q/4$, $P/4$ and $-1/2$ in the $kv,kP,kQ,vP$ positions. Every diagonal entry vanishes. The verifier bounds the logarithmic norm $\mu$ by the maximum absolute row sum of this symmetric matrix, using the whole trial enclosure enlarged by $1/16$ in the weighted norm. If $E$ is a nodal error bound and $R$ bounds the norm of the residual $A_u-f(A)/128$ on the normalized unit interval, the differential inequality for the Euclidean distance gives an error bound throughout the step of

$$
E_{\rm new}=\frac{E+R}{1-\mu/128}.
$$

Here the denominator is positive, $e^{\mu/128}\le(1-\mu/128)^{-1}$ for the nonnegative row-sum bound, and the test $E_{\rm new}<1/16$ closes the continuation argument. Existence throughout each accepted step follows from the polynomial local ODE and this bounded tube.

To bound $R$, expand the vector field at $C+\sigma D$ as a polynomial of degree at most 24 in $u$ and three in $\sigma$. Coefficient absolute sums bound the residual for every $u,\sigma$. For the constant and linear slope modes below time degree eight, the defining recurrence cancels the corresponding coefficients up to fixed-point truncation. Rounding the coefficient of degree $n+1$ alters its derivative coefficient by less than $n+1$ units. Each fixed-point polynomial product accumulates all integer products before truncating its coefficient, with error below one unit. A nested product with an outer polynomial of coefficient norm at most 16 adds at most 16 further units to any coefficient. The factors $1/2,3/2,3/2,1/2$ in the cubic are accounted for explicitly. The per-coordinate guards $16N^2$ and $\lceil(3N+1)4\cdot128/128\rceil$ at $N=8$ cover these truncations for the low-degree coefficients and field coefficient evaluation, respectively. Linear occurrences of $v$ require no nested product. Higher degrees and all quadratic and cubic slope modes contribute their absolute coefficient bounds explicitly. Integer sums round any remaining upper bounds upwards.

The central cell also tracks $w\,\partial_{v_0}X_{\rm state}-D$. Its homogeneous linear part has the same Jacobian bound. On a time step use the linear slope polynomial residual and the additional forcing $[Df(X_{\rm state})-Df(C)]D/128$. With $e_i\ge|X_{{\rm state},i}-C_i|$, the nonzero component bounds before the time scaling are

$$
\tfrac32e_k(2|C_k|+e_k)|D_k|,\qquad
e_Q|D_k|+e_k|D_Q|,\qquad
e_P|D_k|+e_k|D_P|.
$$

The same error update encloses the weighted sensitivity. Since $w>0$, the sign of its $P$ component gives the required sign of $\partial_{v_0}P$. All tests use directed signed integer arithmetic; the reported builds enable a trap on signed overflow. The two optimization settings return identical certified counts. Replay from this directory with Python 3 and a Clang or GCC compiler supporting signed 128-bit integers. [Replay script](replay.py) · [Complete output](receipt.json)
