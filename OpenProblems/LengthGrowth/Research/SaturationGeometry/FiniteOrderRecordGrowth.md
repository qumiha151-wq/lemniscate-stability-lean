# Positive higher time derivatives at large energy–length records

Let \(U=EL\), \(E=\frac12\int k^2\,ds\), and \(F=k_{ss}+\frac12 k^3\). Fix a positive integer \(m\), a waiting time \(T_0>0\), a duration \(S>0\), a record height \(R>0\), and an energy allowance \(\eta>0\). There is a smooth primitive closed planar free elastic flow of turning number one and initial energy one, with an interval \([t_1,t_2]\) satisfying all the following conditions:
   
* \(t_1>T_0,\ t_2-t_1>S,\ U(0)>R\).
* \(U'>0\) from time zero through \(t_2\). Every time in \([t_1,t_2]\) is a strict record relative to its entire past.
* \(U^{(j)}>0\) on \([t_1,t_2]\) for every \(1\le j\le m\).
* \(E(0)-E(t_2)<\eta\).

The construction also permits a prescribed duration in the parabolic units of one initial curvature period, before unit-energy normalization. The initial data depend on the requested order, duration, and height. The theorem addresses testing a sign obstruction at high records. Establishing unbounded growth relative to \(t^{1/4}\) on one global trajectory would require control through an unbounded sequence of intervals.

## Normal variation of a rectangular cell

Use the normal displacement \(vN\) of a unit-speed curve. The variations of curvature and of the derivative in arclength are \(\delta k=v_{ss}+k^2v\) and \(\delta\partial_s=kv\partial_s\). Differentiating \(F\) gives the periodic differential operator
\[
Jv=v_{ssss}+\tfrac52(k^2v_s)_s+
 (3k_s^2+4kk_{ss}+\tfrac32k^4)v.
\]
Indeed \(\delta(k_{ss})=(\delta k)_{ss}+(kv)_s k_s+2kv k_{ss}\).
The free-boundary half-period operator and its instability were studied by Deckelnick, Grunau, Nürnberg, Wheeler and Wheeler, Appendix B. They tested the Hessian with a cosine and evaluated the resulting integral numerically. The curvature direction used below gives an exact Rayleigh quotient and a perturbation of closed initial curves with an explicit force projection. [Free-boundary rectangular elastica](https://arxiv.org/abs/2512.19015)

Choose a nonzero rectangular wave \(k\) of period \(P=2\pi\), so \(k_{ss}=-k^3/2\) and \(H=k_s^2+k^4/4>0\) is constant. On the circle define \(A=-J\), with domain \(H^4_{\rm per}\) in \(L^2_{\rm per}\). It is self-adjoint with compact resolvent and bounded above. This follows by treating the smooth symmetric second-order and multiplication terms as relatively bounded perturbations of \(-\partial_s^4\) with relative bound zero, and using compactness of \(H^4_{\rm per}\hookrightarrow L^2_{\rm per}\). Direct substitution gives
\[
kJk+\tfrac25 H k^2=\tfrac95(k^3k_s)_s,\qquad
\frac{\langle k,Ak\rangle}{\|k\|_2^2}=\tfrac25 H.
\]
The force projection onto the positive spectral subspace is therefore nonzero.

Let \(g(t)=\langle k,e^{tA}k\rangle\). The normalized spectral measure of \(k\) is a probability measure with mean \(2H/5\). Jensen's inequality yields \(g(t)\ge\|k\|_2^2e^{2Ht/5}\) for \(t\ge0\). Let \(\lambda_*>0\) be its highest eigenvalue with positive spectral weight \(w_*=\|\Pi_{\lambda_*}k\|_2^2\). For every fixed integer \(j\ge0\),
\[
e^{-\lambda_*t}g^{(j)}(t)\ \longrightarrow\ w_*\lambda_*^j\ >0 .
\]
To pass through the spectral sum, restrict to \(t\ge1\); \(|\lambda|^j e^{\lambda-\lambda_*}\) is bounded on \((-\infty,\lambda_*]\). In particular there is a common \(t_*>0\) beyond which \(g,g',\ldots,g^{(m-1)}\) are all positive. This argument keeps the squared projection weights, so cancellation of a leading signed coefficient is excluded.

## Closed-flow realization

For small \(\delta\) choose the smooth family \(w_\delta\) of nonconstant antiperiodic-half-period solutions
\[
w_\delta''+w_\delta^3/2=\delta w_\delta,\qquad w_0=k,
\]
with full period \(2\pi\). The fixed-period parametrization by Jacobi cn is given in the linked construction. At initial arclength speed one on a cell set \(k_{\delta,h}=w_\delta+h\). Taking \(h=1/N,\ N\ge2\), rotating successive cells by \(2\pi/N\), and integrating their unit tangents gives a smooth closed immersion. The geometric series of cell displacements is zero. Its turning number one excludes a multiple covering. [Fixed-period family and compact-time parabolic dependence](CheapRecordRuns.md)

For the parameter calculation one may evolve the curvature on a single periodic cell for all small real \(\delta,h\), including the base rectangular wave whose reconstructed plane curve translates after a period. Use arclength speed \(l(t)\) independent of the cell coordinate, \(l(0)=1\). The scalar system in the linked construction has smooth dependence in arbitrarily high Sobolev spaces on \((\delta,h)\) for a short common time. This continues across any **fixed finite** time interval about the stationary base by subdividing that interval and using continuity of the solution map. More explicitly, \(p=lk\) in the clock \(d\tau=l^{-4}\,dt\) solves a semilinear equation with leading term \(-\partial_\xi^4p\); the remaining smooth map sends \(H^b\) to \(H^{b-2}\) for integers \(b\ge4\). The two-derivative smoothing kernel is integrable in time. Smooth parameter dependence holds in each required \(H^b\) by the contraction theorem on a small interval. Applying the equation repeatedly yields the required mixed parameter/time derivatives by taking \(b\) sufficiently large. The ODE for \(l\) and the smooth clock inversion give these statements at fixed physical time. At the zero-force base \(l=1\), the tangential gauge velocity vanishes identically. The geometric uniqueness of the normal flow identifies the closed \(h=1/N\) slices after undoing their tangential reparametrization. Global existence for closed smooth initial data is available for the original flow. [Miura and Wheeler](https://arxiv.org/abs/2404.12619)

Let \(f=\partial_\delta F|_{(0,0)}\) at fixed physical time in this gauge. Initially \(f(0)=k\) since \(F_{\delta,0}(0)=\delta w_\delta\). In the normal force evolution \(F_t=-J_kF\) the coefficients are frozen at the base when taking this first variation, since \(F_0=0\). The gauge adds \(V_{\rm tan}F_s\), whose first variation also vanishes. Therefore \(f(t)=e^{tA}k\). This uses periodicity of the force perturbation alone; it allows the translation vector of the base cell to change with the initial parameters.

Write \(e\) and \(l_c\) for bending energy and length on a single cell, and \(u=e l_c\). Their physical differential identities give
\[
u'=e\int_{\rm cell} kF\,ds-l_c\int_{\rm cell}F^2\,ds.
\]
They apply cell by cell since the endpoint scalar fluxes agree and the tangential gauge is periodic. The base has \(u'=0\). Differentiation at the base gives \(\partial_\delta u'(t,0,0)=e_0g(t)\), \(e_0>0\). Consequently \(\partial_\delta u^{(j)}(t,0,0)=e_0 g^{(j-1)}(t)\) for \(1\le j\le m\).

Choose any finite \(S_0>0\) and work through \(T=t_*+S_0\). The continuous \(g\) has a strictly positive minimum on \([0,T]\); each \(g^{(j-1)}\) has a strictly positive minimum on \([t_*,T]\). Take \(\delta=N^{-1/2}\), \(h=N^{-1}\). The uniform first-order Taylor formula in the two parameters gives
\[
u^{(j)}(t,\delta,h)=\delta e_0g^{(j-1)}(t)+o(\delta)
\]
on the appropriate compact intervals, because \(h=o(\delta)\). Also \(\|F\|_\infty=O_T(\delta)\), so the fractional loss of the positive initial cell energy up to \(T\) is \(O_T(\delta^2)\). On the whole curve \(U=N^2u\) and \(U(0)\to\infty\). Dilate the curve by its initial total energy, comparable to \(N\), to make the new initial energy one. The product remains unchanged; each physical time derivative of order \(j\) acquires a positive factor equal to the dilation factor to power \(-4j\). Time and duration grow by its fourth power. Taking \(N\) sufficiently large gives all four conclusions, with arbitrarily small energy expenditure.

## A test on actual slices

For any smooth periodic curvature \(k\), write \(D=\int F^2\), \(M_6=\int k^6\), and \(H(s)=k_s^2+k^4/4\). For the form of the linearized normal force one has the exact residual identity
\[
\langle k,Jk\rangle=-\tfrac25\int Hk^2+D+\tfrac{27}{10}\int k^3F.
\]
The difference of the two pointwise densities after integration by parts is \(\tfrac3{10}(k^3k_s)_s\). In particular \(1024D\le M_6\) implies \(\langle k,Jk\rangle\le-15M_6/1024\). Here \(k^3F\le k^6/64+16F^2\). The implication holds at every such material slice of an actual flow. [Exact arclength computation](../../LengthGrowth/ActualFlow/RectangularRayleigh.lean) · [Material slice test](../../LengthGrowth/ActualFlow/CurvatureRayleighTest.lean)

For a nonstationary slice, the affine normal-graph second derivative of the bending energy in direction \(kN\) also includes the first variation of arclength. Its value is
\[
\left.\frac{d^2}{d\epsilon^2}E(\gamma+\epsilon kN)\right|_0
=-\tfrac25\int Hk^2+D+\tfrac{17}{10}\int k^3F .
\]
Indeed for a general normal graph \(\gamma+\epsilon vN\) the first derivative vector has tangent/normal components \((1-\epsilon kv,\epsilon v_s)\). Its second derivative has components \((-\epsilon(k_sv+2kv_s),k(1-\epsilon kv)+\epsilon v_{ss})\). The energy density relative to the base parameter is half the squared determinant divided by the fifth power of the speed. On a compact period the speed is uniformly positive for small \(\epsilon\), so one may differentiate under the integral twice. The second derivative density is
\[
v_{ss}^2+4k^2vv_{ss}+k^4v^2+2kk_svv_s+\tfrac32 k^2 v_s^2 .
\]
At \(v=k\), its difference from the integrated-by-parts force-linearization density is \((k^3k_s)_s-k^3F\), proving the formula. For example \(400D\le M_6\) ensures this second derivative is at most \(-M_6/80\) by Cauchy–Schwarz. [Normal graph density and integrated residual](../../LengthGrowth/ActualFlow/NormalGraphHessian.lean)

## A time estimate on one trajectory

Let \(S\) consist of times at which the second variation in direction \(kN\) is nonnegative. For every \(a>0\),
\[
\int_{S\cap(a,\infty)} \frac{E(t)^3}{L(t)^2}\,dt<\infty .
\]
Indeed \(M_6L^2\ge8E^3\) by Jensen applied to \(k^2\). The energy is strictly positive on a closed immersion, hence \(M_6>0\). On \(S\) the actual slice test implies \(M_6<400D\), so the integrand is bounded by \(50D\). The energy identity bounds its integral by \(50E(a)\). [Physical second-variation and moment test](../../LengthGrowth/ActualFlow/PhysicalNormalHessian.lean) · [Time estimates](../../LengthGrowth/ActualFlow/HessianTimeBudget.lean)

Suppose further that \(E(t)\ge e>0\) along this one trajectory. Since \(L(t)=o(\sqrt t)\), eventually \(L^2\le t\); the nonnegative-second-variation times have finite logarithmic measure on this tail. For every \(C>0\), every sufficiently late continuous doubling interval \([T,2T]\) contains a time at which **both** \(CD<M_6\) and the energy second variation is at most \(-M_6/80\). To see this, minimize \(D\) on the interval and call the minimizer \(u\). Then \(TD(u)\le E(T)-E(2T)\le E(0)\), while \(M_6(u)L(u)^2\ge8e^3\) and \(L(u)^2/T\to0\) uniformly on the interval. Thus \(D(u)/M_6(u)\to0\). A single curve with a positive energy floor would repeatedly visit these genuine negative directions. Instability alone does not give a lower bound on its evolving force projection onto those directions.

There is a direct length consequence. Suppose this second variation is nonnegative at every time later than \(T\ge0\). Then \(L E^{10}\) is nonincreasing on \([T,\infty)\), and at every \(t\ge T\) either \(L(t)\le2L(T)\) or
\[
L(t)^{11}\le2048\,L(T)E(T)^{10}(t-T)^5 .
\]
In particular \(L(t)=O(t^{5/11})\) under the stated sign condition. Indeed \(E^3\le50DL^2\), and Cauchy–Schwarz gives \(E^2(L')^2\le2E^3D\le100D^2L^2\); differentiating \(LE^{10}\) proves the monotonicity. If the length has more than doubled, select \(s\in[T,t]\) with \(L(s)=L(t)/2\). The physical secant inequality gives \(L(s)^2\le(t-T)E(s)^2\). Raising to the fifth power, multiplying by \(L(s)\) and applying the monotonicity proves the bound.

The exact periodic Rayleigh identity, the force-linearization test on an actual slice, the differentiated normal-graph density and integrated identity, the weighted and doubling-time statements, and the conditional \(5/11\) length exponent are checked in Lean. The identification of the density with the affine normal-graph bending energy uses the Frenet computation and differentiation under a compact-period integral above. The cell semigroup and nonlinear finite-order realization are proved above in writing.
