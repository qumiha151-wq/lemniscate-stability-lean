# Real two-plane proof of the group bound

In the notation of the [two-column argument](ShortShooting.md),
let $x=(k,p,F,G)$ denote the four coordinates of the **linear** system
$x'=Ax$, so $k'=p$, $p'=F-3k/2$, $F'=G-\bar\omega k$ and $G'=-F-k/2$.
Use the maximum norm for the initial vector $x$.

With $.11503<\bar\omega<.11504$, endpoint substitution and monotonicity give
$$
 16a^2\big((5/4+2a^2)^2-2\big)=\bar\omega^2,\qquad .2895<a<.2896 .
$$
For $h=\pm a$ put $u=\bar\omega/(4h)$, $w=5/4+2a^2$, $v=w+u$,
$j=w-1$, $\ell=3/2-w$. Then $v(w-u)=2$. Direct multiplication gives
$$
 M_h=\begin{pmatrix}\ell-u&2h\\-2h(w-u)&j-u\end{pmatrix},
 \qquad
 A\binom{I}{M_h}=\binom{I}{M_h}
   \begin{pmatrix}0&1\\-v&2h\end{pmatrix}.
$$
The two graphs are complementary since
$D=\det(M_h-M_{-h})=4u^2+16a^2w>1.9$. Write $P_h$ for projection onto
the graph of $M_h$ along the opposite one. Solving
$(M_h-M_{-h})(k_h,p_h)^t=(F,G)^t-M_{-h}(k,p)^t$ shows that the first two
coordinates of $P_h x$ are
$$
 \binom{k_h}{p_h}=\frac12\binom{k}{p}
 +\frac1D
 \begin{pmatrix}
 2uj&4hj&-2u&-4h\\
 4h(u^2-w\ell)&2uj&4hw&-2u
 \end{pmatrix}x .
$$
Since $|u|<.1$, $w<1.42$, $0<\ell<1/12$, both row sums are bounded by
$$
 \frac12+\frac{2|u|w+4a(w+|u^2-w\ell|)}D
 <\frac12+\frac{.2(1.42)+1.16(1.42+.12)}{1.9}<1.6 .
$$

## One quadratic form gives the four estimates

On this plane $k'=p$ and $p'=-vk+2hp$. Set $D_0=vk^2-2hkp+p^2$. Then
$$
 D_0'=2hD_0,\qquad D_0(t)=e^{2ht}D_0(0),\qquad D_0\ge0.
$$

For any output row $(b,c)$ a single square completion gives

$$
 (v-h^2)(bk+cp)^2+\big[(hb+vc)k-(b+hc)p\big]^2
     =(b^2+2hbc+vc^2)D_0 .
$$

The multiplier on the right is at most $v$ for all four outputs. For $k,p$ it is $1,v$. For $F$ it is $(3/2-v)^2+6h^2$, at most $0.58$ since $1.3\le v\le1.6$ and $|h|\le0.3$. In the last row $b=\bar\omega-2hv$ and $c=3/2-v+4h^2$, so $hb\le0$, $|b|\le0.9$ and $0\le c\le0.55$. The bound is $0.9^2+1.6(0.55)^2=1.294<1.3$.

At time zero, $D_0(0)\le (1.6+0.6+1)(1.6)^2 |x|^2$. Thus $vD_0(0)\le9(v-h^2)|x|^2$ and
$$
 \|e^{At}P_h\|\le3e^{ht}\qquad(t\in\mathbb R).
$$

Finally $P_s=P_{-a}$, $P_u=P_a$, and $B_*=(-M_{-a}\ \ I)$ annihilates
exactly the stable plane. For $h=-a$ one has $1.3182<v<1.3185$.
Substituting in
$$
 B_*=\begin{pmatrix}
 v-3/2&2a&1&0\\
 -\bar\omega-2av&v-3/2-4a^2&0&1
 \end{pmatrix}
$$
gives $\|B_*-B_0\|\le10^{-3}$ and $\|B_0\|,\|B_*\|\le4$ for the same
$B_0$ as in the shooting argument.

## Lean scope

[Root.sharp](../../LengthGrowth/ActualFlow/RealPlaneSharp.lean) supplies both exponential bounds used in [the two-parameter terminal matching argument](ShortMatching.md). The proof uses [the two explicit projections](../../LengthGrowth/ActualFlow/RealPlaneProjection.lean), [the square identity](../../LengthGrowth/ActualFlow/RealPlaneEnergy.lean), [the four output rows](../../LengthGrowth/ActualFlow/RealPlaneBounds.lean), [the oscillator](../../LengthGrowth/ActualFlow/RealPlaneWave.lean) and [its identification with the tail operators](../../LengthGrowth/ActualFlow/RealPlaneBlock.lean).

The theorem `LengthGrowth.RotatingFront.RealPlanes.short_profile` constructs the whole-line profile from a `Short.FiniteArc` alone. The root, projections, operator estimates, contraction, gluing and infinite tail are now internal to the proof. Existence of the finite arc with the required two-parameter estimates is still supplied by the written argument and the independent rational calculation. The subsequent use in the closed-curve PDE is separate. [Audit](RealPlanesVerification.json)
