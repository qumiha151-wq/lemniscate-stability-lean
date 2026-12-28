# An explicit radius for the common disk

[Lean constants](../../PhaseHulls/Research/RadiusConstants/README.zh.md) · [Common disk on the original flow](../../PhaseHulls/PhaseHullFlow/CommonDisk.lean). The formula for $\rho$ is explicit. Compactness supplies the frequency threshold.

This note gives one explicit constant $\rho$ in (2) of [the common disk theorem](StrictPhaseHulls.md). The threshold $K_0$ still comes from compactness. We use the same notation, in particular $b>0$ is the oscillator mean and $T_0$ is the physical duration. All constants below depend only on $c,C,T_0$ and the fixed oscillator.

Set

$$
 \begin{gathered}
 P_-=b c^{3/2},\qquad P_+=b C^{3/2},\qquad
 \lambda=3b c^2,\qquad \Lambda=3b C^2,\\
 \gamma=\min(1,1/(4\Lambda)),\qquad
 \nu=\min(2\lambda\gamma,1/4).
 \end{gathered}
$$

Define

$$
 \begin{gathered}
 H=\left(P_++\frac{C^2}{c^{5/2}T_0}\right)^{1/2},\\
 J=H e^\gamma(1+T_0)^{1/4-\nu}
     \left(\frac{\pi}{\gamma}\right)^{1/4}
     \left(1+\frac2{P_-}\sqrt{\frac{\pi(1+T_0)}{\gamma}}\right)^{1/2}.
 \end{gathered}
$$

Then a valid choice is

$$
 h=\min\left(\frac12,\frac{P_-}8,J^{-1/(2\nu)}\right),\qquad
                      \boxed{\rho=\frac{h}{12\sqrt C}}.                 \tag{1}
$$

## Uniform initial data for the comparison angle

The phase period satisfies $P_-\le\mathcal P\le P_+$. Indeed the winding identity in Section 2 of [exact phase coordinates](../../../LengthGrowth/Research/LongChords/PhaseCoordinates.md) gives $\mathcal P=\lim_j b\int\sqrt{S_j}\,d\sigma$ along slices of bounded $d_j$. Such slices exist by the time integral bound. The stress and length bounds apply on every slice. That same paper gives $r=S^{-1/2}$ at almost every interior point. Thus $C^{-1/2}\le r\le c^{-1/2}$, including the $L^2$ traces, and $\lambda\le3b r^{-4}\le\Lambda$.

The phase energy $M=\int r^{-1}\,da$ is at most $P_+\sqrt C=b C^2$. Its dissipation gives

$$
 3b c^{5/2}\int_0^{T_0}\|\xi_a\|_2^2\,dt\le b C^2.
$$

Choose a regular time $t_*\in[T_0/3,2T_0/3]$ with

$$
 \|\xi_a(\cdot,t_*)\|_2^2\le\frac{C^2}{c^{5/2}T_0}.
$$

The initial comparison angle at reverse time zero has $\|\theta_0'\|_2=\|\xi_a(\cdot,t_*)\|_2$. Smooth the initial lift by convolution, preserving its increment. The norms of the smoothed derivatives do not increase. Thus the nonnegative majorants $p_i$ in Section 3.1 of the common disk theorem have $\|p_i(\cdot,0)\|_2\le H$.

## The comparison modulus

For $D_0=h^2+z\le1+T_0$ the periodic sum

$$
 G(x)=\sum_{n\in\mathbb Z}\exp(-\gamma(x+n\mathcal P)^2/D_0)
$$

has integral $\sqrt{\pi D_0/\gamma}$ per period. For $|x|\le\mathcal P/2$, terms of index $\pm n$ with $n\ge1$ have $|x\pm n\mathcal P|\ge n\mathcal P/2$. Bounding the resulting decreasing sum by its integral gives

$$
 \|G\|_\infty\le1+2\sum_{n\ge1}\exp(-\gamma n^2\mathcal P^2/(4D_0))
 \le1+\frac2{P_-}\sqrt{\frac{\pi D_0}{\gamma}} .
$$

The periodized barrier in (7) of the common disk theorem is $e^\gamma h^{2\nu}D_0^{-\nu} G$. Apply $\|G\|_2^2\le\|G\|_\infty\|G\|_1$ and $1/4-\nu\ge0$. At every reverse time $0\le z\le t_*$ and center $a_0$ this gives

$$
 \int_{a_0-h}^{a_0+h}|\theta_{i,a}(a,z)|\,da\le J h^{2\nu}\le1 .
$$

By convergence on lifts, the angle oscillation on each such interval is at most one radian, also at $z=t_*$ corresponding to physical time zero. The comparison identity in Section 3.2 gives this modulus for the continuous representative of the actual limiting direction there.

## From every projection to one disk

For any unit vector $e_0$, at some $a_0$ the continuous direction $\xi(a_0,0)$ is parallel to $e_0$. Otherwise its projection on the perpendicular direction would have constant strict sign, contradicting $\int r\xi\,da=0$. On $[a_0-h,a_0+h]$ the projection on $e_0$ thus has constant sign and magnitude at least $\cos 1\ge 1/2$. Integrating $Y_a=r\xi$ on this interval shows that the width of the initial phase hull in every direction is at least $w=h/\sqrt C$.

Take diameter endpoints of this hull at distance $D_1>0$. Its width perpendicular to the diameter gives a third point at distance at least $w/2$ from the diameter line. The triangle so obtained has area at least $D_1w/4$ and perimeter at most $3D_1$. Its inscribed disk has radius at least $w/6$. This disk lies in every limiting hull, including the endpoint clock intervals. The subsequence argument in Section 6 of the common disk theorem retains half this radius in the original sequence after normalization, proving (1).
