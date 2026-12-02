# Certified initial perturbation rates and early vertical overlap

For each of two frozen smooth closed initial curves, the logarithmic growth rate of the arclength $L^2$ norm of every infinitesimal normal perturbation of the free elastic flow is at most $2{,}560{,}000$ at the initial time. A periodic two-by-two matrix certificate checks all spatial modes. For the numerical migration candidate **free_zero3**, the genuine flow also satisfies a finite-time estimate. Its vertical projection contains $[-0.020,0.020]$ throughout $0\le t\le0.000019890$. Upward separation from the **initial** image is impossible through $t=0.000322032$, and downward separation is impossible through $t=0.000490379$. The proposed migration is at physical time about **23.7**, whose true terminal height remains uncertified by these estimates. [Frozen input and numerical trajectory](../PositiveNumericalCandidate/README.md)

The mathematical deductions below are written proofs. The two spatial inequalities and the numerical bounds for the time windows are verified by outward interval arithmetic. The underlying periodic variation identity also has a Lean formalization in the Migration project. [Normal variation calculation](../WeakContact/NormalStability.md) · [Lean periodic identity](../../Migration/NormalJacobiEnergy.lean)

## A periodic matrix certificate for the logarithmic rate

Use $X_t=-FN$, $F=k_{ss}+k^3/2$, instantaneous arclength $s$, and counterclockwise normal $N$. If $Z$ is the normal component of an initial-data variation in pure normal material gauge, then
$$
 \mathcal A(Z):=\tfrac12\frac{d}{dt}\int Z^2\,ds
 =-\int (Z_{ss}+\tfrac74 k^2 Z)^2\,ds-\int k^2 Z_s^2\,ds
       +\int V Z^2\,ds,\qquad V=\tfrac{29}{16}k^4+\tfrac12 k_s^2.
$$
The moving measure is included in this identity. Its right side defines a periodic form on the initial slice for every smooth real $Z$. Pointwise maximization of $V$ gives one upper bound for $\mathcal A(Z)/\|Z\|_2^2$. The following certificate retains the two negative squares.

Choose $m=40$, set $\xi=ms$, $K=k/m$, $V_0=29K^4/16+(k_s/m^2)^2/2$, and write $z(\xi)=Z(s)$. Let
$$
 y=(z,z_\xi)^t,\quad u=z_{\xi\xi}+\tfrac74 K^2z,\quad
 A=\begin{pmatrix}0&1\\-7K^2/4&0\end{pmatrix},\
 B=\binom{0}{1},\qquad C=\operatorname{diag}(1-V_0,K^2).
$$
Then $y_\xi=Ay+Bu$ and $m^4\|Z\|_2^2-\mathcal A(Z)=m^3\int (u^2+y^tCy)\,d\xi$. For any continuous, piecewise $C^1$, periodic symmetric real matrix $P$, set
$$
 S=C+P_\xi+A^tP+PA-PBB^tP .
$$
Completing a square gives $u^2+y^tCy=(u+B^tPy)^2+y^tSy-\partial_\xi(y^tPy)$. If $S$ is positive semidefinite almost everywhere, integration proves $\mathcal A(Z)\le m^4\|Z\|_2^2$. The derivative integrates to zero by continuity at each knot and by periodicity. In any regular material coordinate $x$, one has $P_\xi=P_x/(m|X_x|)$.

For each input the supplied $P(x)$ is linear between 65,536 equally spaced knots of the material circle. Its entries at the knots are integers divided by $2^{16}$. Write the entries at a variable point as $P_{11}=a$, $P_{12}=b$, $P_{22}=c$. Then
$$
 \begin{aligned}
 S_{11}&=1-V_0+a_\xi-\tfrac72 K^2 b-b^2,\\
 S_{12}&=b_\xi+a-\tfrac74 K^2 c-bc,\\
 S_{22}&=K^2+c_\xi+2b-c^2 .
 \end{aligned}
$$
The verifier proves strict positivity of $S_{11}$ and $S_{11}S_{22}-S_{12}^2$ on each open knot interval, allowing dyadic subdivision. The exact rational Fourier velocity input is $p=X_x$. With $q=p_x$, $r=p_{xx}$ and $g=|p|$, complex notation gives
$$
 k=\operatorname{Im}(q/p)/g,\qquad
 k_s=\big(\operatorname{Im}(r/p-(q/p)^2)/g-k\operatorname{Re}(q/p)\big)/g.
$$
An Arb inverse DFT encloses the derivatives of $p$ through order four at mesh nodes. Taylor enclosures on each closed subcell use the absolute Fourier coefficient sum for its fifth derivative. The speed is separated from zero. The matrix test uses the constant one-sided derivative of the linear interpolant on each knot interval.

| Input | Certified upper rate $m^4$ | Certified lower bound on $\sup V$ | Verified subcells |
|---|---:|---:|---:|
| free_zero2 | 2,560,000 | 8,141,673 | 70,337 |
| free_zero3 | 2,560,000 | 8,350,846 | 70,510 |

The comparison is with the ceiling obtained by dropping the negative squares. The strict initial spatial inequalities persist on a sufficiently short smooth flow interval by continuity. No duration for that persistence is used in the next result. [free_zero2 matrix verification](free_zero2.matrix.verified.json) · [free_zero3 matrix verification](free_zero3.matrix.verified.json)

## Explicit time windows for the actual flow

Let $Y$ be the vertical coordinate, $E=\frac12\int k^2\,ds$, and $D=\int F^2\,ds$. Fix a height $h$, a side $\sigma\in\{-1,1\}$ and a width $r>0$. Put
$$
 c(Y)=\min(1,\max(0,\sigma(Y-h)/r)),\qquad M(t)=\int c(Y)^2\,ds .
$$
Positive $M(t)$ gives a point strictly on the selected side of $h$. Differentiating the weighted arclength using $(ds)_t=kF\,ds$ gives
$$
 |M'|\le \sqrt D\,\big(\sqrt{2e}+2\sqrt M/r\big),\qquad E(t)\le E(0)\le e .
$$
Indeed $\|k c^2\|_2\le\sqrt{2e}$ and $\|2c c' N_y\|_2\le2\sqrt M/r$. The Lipschitz cutoff gives an absolutely continuous mass. Its composition with each smooth material height has the chain rule almost everywhere, since the height derivative is zero almost everywhere on a time level set where the cutoff has a corner. Fubini and compact smooth bounds justify the integrated inequality. This is the weighted-length argument of the earlier two-endpoint energy barrier, applied with the measured initial mass. [Two-endpoint energy argument](../MigrationTwoEndpointEnergyBarrier.txt)

Set $A_0=\sqrt{2e}$ and $b=2/r$. The increasing primitive with derivative $(A_0+b\sqrt M)^{-1}$ and value zero at zero is
$$
 J(M)=\frac{2}{b^2}\big[b\sqrt M-A_0\log(1+b\sqrt M/A_0)\big].
$$
If the mass vanishes by time $t$, the transformed derivative and the energy law give $J(M(0))\le\sqrt{t\int_0^t D}\le\sqrt{te}$. Thus any verified lower bound $m_0\le M(0)$ keeps the mass positive for $t<J(m_0)^2/e$. All reported terminal times were rounded strictly below this threshold.

The initial Fourier primitive has zero constant coefficient in the supplied material parameter. On 32,768 closed cells the verifier bounds speed and curvature using the same derivative enclosures, computes an upper Riemann sum for $E(0)$, and encloses height throughout each cell from its node height and cell speed bound. Lower Riemann sums for the four masses use each cell's lower speed bound. It also checks that the initial highest point is above $0.230$ and its lowest point below $-0.328$. The certified energy ceilings are $799$ for free_zero2 and $804$ for free_zero3. [Initial mass verifier](initial_mass.py)

| Height $h$ | Side retained | Width $r$ | free_zero2 mass lower bound | Positive through | free_zero3 mass lower bound | Positive through |
|---:|:---:|---:|---:|---:|---:|---:|
| $-0.020$ | below | 0.080 | 11.642 | 0.000020136 | 11.617 | 0.000019890 |
| $0.020$ | above | 0.095 | 10.733 | 0.000021272 | 10.789 | 0.000021239 |
| $0.230$ | below | 0.230 | 37.191 | 0.000325309 | 37.183 | 0.000322032 |
| $-0.328$ | above | 0.290 | 42.944 | 0.000495125 | 42.954 | 0.000490379 |

By connectedness the vertical projection is an interval. The first two rows give a common projected interval for all photos up to the smaller of their times. The last two compare a later photo to the initial photo, which has a point on the opposite side of the indicated height. These windows concern vertical separation of the specified trajectories. [free_zero2 time windows](free_zero2_mass.json) · [free_zero3 time windows](free_zero3_mass.json)

## Replay

From this directory run the following commands with Python 3.12.

~~~text
python -m pip install python-flint==0.9.0
python replay.py
~~~

The replay reads the [free_zero2 input](free_zero2.curve.json) locally and the [free_zero3 input](../PositiveNumericalCandidate/free_zero3.curve.json) from the neighboring published directory. It uses no floating trajectory or optimizer. Each matrix file stores the three channels of signed little-endian 32-bit third differences, zlib-compressed and base64-encoded. Three cumulative sums per channel, each starting at zero, recover the signed knot numerators. The checker tests every subcell and compares all four reports, including input and certificate digests. Its temporary outputs leave the supplied data unchanged. [Rate verifier](verify_rate.py) · [Replay driver](replay.py)
