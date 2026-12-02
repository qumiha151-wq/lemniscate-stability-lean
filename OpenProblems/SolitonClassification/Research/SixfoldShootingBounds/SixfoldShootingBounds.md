# Fixed numerical bounds for the sixfold elastic expander

The sixfold homothetic expander in the preceding construction is embedded and has twelve simple inflections. Here the Lean existence argument uses three explicit numerical checks on a fixed parameter box. It constructs the actual shooting derivative from the flow, including the contribution from varying the terminal time. A separate kernel proof encloses the actual initial segment and places it in the open sector through arclength $1/16$. [Five certified profiles and the embeddedness proof](../TwoInflectionProfiles/TwoInflectionProfiles.md)

## A larger box at the same root

Write $u=(d,k_0,\ell)$, let $c=(2.721011746495837,2.3996269478895877,2.5176639590121384)$ with these decimal values taken exactly, and let $r=2^{-18}$. The box $Q$ is the closed maximum-norm ball of radius $r$ about $c$. Use the normalized state $(k,v/8,p,q,b,\phi)$ with $b=0$ and the actual residual

$$G(u)=(v(\ell),q(\ell),\phi(\ell)-\pi/6).$$

The theorem `sixfold_evolution_of_enclosures` takes the following three numerical inputs.

1. At every parameter in $Q$ and every $0\le s\le\ell$, the first five normalized state coordinates lie at least $1/100$ inside the closed bounds $(17/2,9/2,17/2,17/2,1/50)$ in absolute value.
2. Each coordinate of $G(c)$ has absolute value at most $r/16=2^{-22}$.
3. Each entry of the true three-by-three endpoint Jacobian on $Q$ differs by at most $1/100$ from the corresponding entry of

$$J=\begin{pmatrix}0.358&7.862&6.140\\-0.718&3.738&2.533\\0.023&-3.242&-2.217\end{pmatrix}.$$

The kernel verifies the algebra for a fixed preconditioner

$$B=\begin{pmatrix}-0.043&-1.473&-1.802\\-0.911&-0.556&-3.158\\1.332&0.798&4.149\end{pmatrix}.$$

In the maximum norm it proves $\|B\|\le7$ and $\|I-BJ\|\le3/100$. The latter bound implies that $B$ is injective. The entry bounds give $\|J-DG\|\le3/100$, hence $\|I-BDG\|\le1/4$. The center displacement is at most $7r/16$. These bounds imply a unique fixed point of $u\mapsto u-BG(u)$ in $Q$. At this point the terminal conditions hold exactly, including the irrational seam angle. Reflection supplies a smooth unit-speed closed curve of length $12\ell$ and total signed curvature $2\pi$, with its actual pure-normal free elastic evolution. The earlier box has the same center and radius $2^{-40}$, so its certified root is this unique root. [Concrete shooting conditions and the physical conclusion](../../SolitonClassification/SixfoldShootingBox.lean)

## Differentiation along the true flow

The clipped global support flow agrees with the polynomial physical ODE on the specified tube. Suppose one trajectory on $[0,T]$ has margin $\delta>0$. The time speed is at most 75, and displacing the initial value a distance $R$ changes its position at time $t\ge0$ by at most $R\exp(17t)$. Set $U=T+\delta/300$ and $R=\delta/(2\exp(17U))$. Up to $T$ the effect of changing the initial value is at most $\delta/2$. During the additional interval the reference trajectory moves at most $\delta/4$. Thus entire nearby six-dimensional trajectories remain inside the polynomial region through $U$. The known joint strict differentiability theorem applies at the previously terminal time $T$. This derives differentiability from the checked position enclosure.

In parameter direction $w=(w_d,w_k,w_\ell)$, the initial variation of the normalized state is $(w_k,0,-w_d,0,0,0)$. Its propagated column satisfies the true linear variational ODE with that initial value. At the endpoint one adds $w_\ell$ times the actual vector field, and then extracts $(8h_1,h_3,h_5)$ to obtain the residual derivative. This gives both initial-data columns and the moving-time column used in the interval calculation. [Strict derivative and variational ODE](../../SolitonClassification/AxisShootingDerivative.lean) · [Physical five-coordinate variation](../../SolitonClassification/AxisPhysicalVariations.lean)

## The initial segment in the kernel

For every $u\in Q$, one has $2.7<d<2.8$ and $2.39<k_0<2.41$. The validated coordinate speed bounds $(36,40,75,75,0,17/2)$ give on $[0,1/16]$ the stated margin $1/100$, positivity of the actual curvature and $|\phi|\le17/32$. The reconstructed tangent in the drawing frame is $(-\sin\phi,\cos\phi)$. Its vertical component is positive, so height increases strictly and the actual initial arc is injective. The two coordinate displacements from $(d,0)$ are at most $s$. Since $\sin(\pi/6)=1/2$, the signed distance to the terminal seam is positive as well. These conclusions hold for the whole parameter box from the exact input bounds. [Kernel-checked initial geometry](../../SolitonClassification/SixfoldInitialSector.lean)

## Numerical replay

Run `python replay_sixfold.py` with Python 3 and `python-flint` 0.9.0 from this directory. It imports the independently rerunnable Taylor enclosure previously released with the five-profile construction. It computes all three numerical inputs above with outward rounding, 256 time cells, Taylor order 16 and Arb precision 192. The kernel proofs cover strict differentiability, the variational ODE, fixed numerical matrix arithmetic, the implication from the three numerical inputs to a closed physical flow, and the initial sector. The full-interval enclosures used to instantiate the three inputs are currently checked in Arb. [Replay program](replay_sixfold.py) · [Exact dyadic enclosure endpoints](sixfold_bounds.json)
