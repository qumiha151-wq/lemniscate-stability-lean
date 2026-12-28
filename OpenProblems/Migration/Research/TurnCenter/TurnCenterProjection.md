# A fixed disk from the signed curvature center

Let $X$ be a smooth closed immersed free elastic flow of turning number $1$ or $-1$. Write $L$ for length, $B=\int k^2\,ds$, $R=2\pi/B$ and $U=LB$. Orient the curve positively and put
$$
              C(t)=\frac{1}{2\pi}\int X k\,ds .
$$
Equivalently divide the numerator by the signed total turn, which makes this definition independent of orientation.

**Theorem.** If $U(0)\le 4\pi^2+12$, then for every $0\le s\le t$,
$$
 \overline B\left(C(s),\frac{13}{25}R(s)+\frac1{100}R(t)\right)
                     \subseteq\operatorname{conv}X(t).
$$
In particular, the flow cannot migrate across a line. If the energy hypothesis first holds at a later time, the assertion holds for all pairs from that time onward.

[Novaga](https://arxiv.org/abs/2611.07242) uses an expanding inverse-energy radius and the arclength centroid, with an initial excess bound $8/3$. Our [previous estimate](../DefectFour/FixedDisk.md) gives excess $4$. The new ingredients are the signed curvature center, a force reflection in a real Hilbert space, and cancellation of the first harmonic by closure. This is a sufficient condition. It does not locate the minimum excess permitting migration.

## Geometry of one time slice

Set $\lambda=L/(2\pi)$, $z=s/\lambda$ and $Y=(X-c)/\lambda$, where $c$ is the arclength centroid and $s$ temporarily denotes arclength. All averages and $L^2$ norms in the following calculation use $dz/(2\pi)$. Write
$$
 T=Y_z=e^{i(\alpha+z+\phi)},\qquad N=iT,\qquad
 K=\lambda k=1+u,\quad u=\phi_z,\quad
 x=\|u\|_2,\quad m=\|\phi\|_2,\quad q=\|u_z\|_2 ,
$$
with mean-zero periodic $\phi$. Then $U=4\pi^2(1+x^2)$ and $\lambda/R=1+x^2$. Assume for now $U\le4\pi^2+12$, so $x\le0.56$.

Closure and $|e^{iy}-1-iy|\le y^2/2$ give $|\widehat\phi_{\pm1}|\le m^2/2$. Parseval yields
$$
 m\le x,\qquad 4m^2\le x^2+3m^4/2,\qquad q^2\ge4x^2-3m^4/2.
$$
Inserting $m\le0.56$ into the second inequality gives $m^2\le0.29 x^2\le0.1$. Inserting this again gives $m\le0.52x$, and $q\ge1.98x$. By Cauchy–Schwarz on frequencies of magnitude at least two, using $\sqrt{\pi^2/3-2}<1.14$,
$$
 \|\phi\|_\infty\le m^2+1.14x\le1.3x,\qquad
 \|u\|_\infty\le m^2+1.14q\le1.22q.
$$

The first harmonic of $Y$ traces a circle of radius $|\widehat T_1|\ge1-m^2/2$. The other harmonics give a position error at most $\sqrt{\pi^2/3-1}\,m\le1.52m$, since $\|T-e^{i(\alpha+z)}\|_2\le m$ and $T$ has zero mean. Thus its support in each unit direction is at least $1-m^2/2-1.52m$.

The curvature center differs from the arclength centroid only at second order. Indeed $Z=Y+N$ satisfies $Z_z=-uT$ and $\langle uN\rangle=0$ by periodicity of $T$ and closure. Therefore
$$
 \frac{C-c}{\lambda}=\langle uY\rangle=\langle uZ\rangle
     =\langle\phi u T\rangle=-\tfrac12\langle\phi^2 K N\rangle .
$$
Its norm is at most $(m^2+1.3mx^2)/2$. In physical units, for any unit vector $e$,
$$
 \max (X-C)\cdot e
 \ \ge\ R(1+x^2)(1-0.791x-0.271x^2-0.338x^3)
 \ \ge\ 0.54 R.                                                     \tag{1}
$$
The polynomial is decreasing on $[0,0.56]$ since its derivative is at most $-0.791+1.458x-3.387x^2<0$.

## A reflection of the force

Write $F=k_{ss}+k^3/2$, $f=\lambda^3 F=K_{zz}+K^3/2$ and $g=4-K=3-u$. Integration by parts cancels the signed third moment,
$$
 \langle gf\rangle=\tfrac32+3x^2+q^2-\tfrac12\langle u^4\rangle
                         \ge\tfrac32+6x^2 .                          \tag{2}
$$
Indeed $\langle u^4\rangle\le(1.22q)^2x^2$, and $(1-1.22^2\cdot0.56^2/2)1.98^2>3$.

The slice bound is preserved by the [signed-turn theorem](../../../LengthGrowth/Research/NashDeficit/NashDeficit.md). For an independent check, a nonnegative derivative of $U$ would give $\|f\|_2^2\le(1+x^2)\langle Kf\rangle/2$ and hence $\|f\|_2\le(1+x^2)^{3/2}/2$ for nonzero $f$. This contradicts (2) whenever $0<x\le0.56$. Indeed
$$
      (3+12x^2)^2-(9+x^2)(1+x^2)^3
       =x^2(44+114x^2-12x^4-x^6)>0.
$$
Thus the upper level cannot be crossed.

In normal gauge, $X_t=-FN$ and $\partial_t(k\,ds)=-F_{ss}\,ds$. Integrating twice by parts yields $C'=-\pi^{-1}\int kFN\,ds$. Since $(k^2 T/2+k_s N)_s=FN$, a constant may be subtracted from $k$ in this integral. With $h=u(N\cdot e)$, the energy identity $B'=-2\int F^2\,ds$ gives
$$
  C'\cdot e=-2\lambda^{-3}\langle hf\rangle,\qquad
  R'=2\lambda^{-3}\|f\|_2^2/(1+x^2)^2 .
$$

In any real inner product space $2\langle g,f\rangle f-\|f\|^2g$ has norm $\|f\|^2\|g\|$. Pair it with $h$ and use the triangle inequality to get
$$
 2\langle g,f\rangle|\langle h,f\rangle|
 \le\|f\|^2\big(\|g\|\|h\|+|\langle h,g\rangle|\big).
$$
Here $\|g\|_2=\sqrt{9+x^2}\le3.06$, $\|h\|_2\le x$ and $|\langle hg\rangle|\le x^2$ since $\langle uN\rangle=0$. Consequently
$$
 \frac{|C'|}{R'}\le
 \frac{(1+x^2)^2(3.06x+x^2)}{3+12x^2}\le0.52.                       \tag{3}
$$
The expression increases on $[0,0.56]$ since the derivative of $x(1+x^2)^2/(1+4x^2)$ has positive numerator $(1+x^2)(1+x^2+12x^4)$.

Integrating (3) and applying (1) at the later time gives support at least $0.52R(s)+0.02R(t)$ about $C(s)$ in every direction. This proves the asserted closed disk inclusion with room to spare. In particular the earlier center belongs to both convex hulls.

[Lean scalar bounds](../../Migration/TurnCenterBounds.lean) · [Reflection, mobility and disk](../../Migration/TurnCenterProjection.lean) · [Kernel audit](TurnCenterProjectionVerification.json)

The Lean modules verify the scalar estimates from the stated moment bounds, the Hilbert space reflection and mobility inequality, and disk inclusion from support and drift. The later [one-turn theorem](../../TurnCenter/Research/OneTurnDisk/README.zh.md) derives these inputs from the original flow, including the Fourier estimates and time derivative of the curvature center.
