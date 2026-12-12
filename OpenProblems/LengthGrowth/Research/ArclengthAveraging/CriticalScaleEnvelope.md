# The critical scale supremum can increase, even at arbitrarily large values

For the family $J_r$ of [arclength averages](BendingDecayByAveraging.md), put
$$
 \mathcal Q(X)=\sup_{r>0} r(E-J_r),\qquad U=EL.
$$
For **every** kernel and every choice of cutoffs allowed in Section 1 there, some smooth closed free elastic flows have $\mathcal Q$ strictly increasing on a positive time interval. Its value on such intervals can be arbitrarily large even at fixed turning number zero. The construction uses different initial immersions. This rules out monotonicity at the maximizing scale as a general proof of a bound on $\mathcal Q$. It leaves open a bound depending on the initial curve.

## Exact formula on an open set

Use $b_0,\sigma=b_0/16,P_0,\rho,b,\chi$ from Section 1 of the linked proof and write
$$
         c=\sqrt{\sigma}/P_0,\qquad
         C_*=\max_{z\ge0} z\big[1-\chi(z^2/b(0))\big]\ge\sqrt{b_0/2}.
$$
If $U<8P_0^2$, then
$$
                            \mathcal Q=C_*\sqrt{U}.                    \tag{1}
$$
Indeed at $r\ge cL$ all nonconstant harmonics of $e$ and $T$ vanish under convolution, since the Fourier support of $\rho$ lies strictly inside $(-2\pi c,2\pi c)$. Thus $A_r=r^2 E/L$, $B_r=0$ by closure, and
$$
             r(E-J_r)=\sqrt U\, z[1-\chi(z^2/b(0))],\qquad z=r\sqrt{E/L}.
$$
The restriction on $z$ is $z\ge c\sqrt U$, and the lower endpoint is strictly below $\sqrt{b_0/2}$. This excludes no maximizers. The remaining scales contribute at most $cU<C_*\sqrt U$, proving (1).

## Strict growth near a lemniscate

For clarity the required initial variation can be computed directly. Take the Bernoulli lemniscate in its usual unit-radius normalization. On a positive lobe in polar coordinates $r^2=\cos(2\theta)$ with $\theta$ increasing from $-\pi/4$ to $\pi/4$, one has
$$
 r_s=-\sin(2\theta),\quad \theta_s=r,\quad
 k=3r,\quad k_s^2=9-k^4/9,\quad k_{ss}=-2k^3/9.
$$
Indeed the tangent angle is $3\theta+\pi/2$. Continue with signed radius through the two simple zeros, equivalently solving $r_{ss}=-2r^3,\ \theta_s=r$ through both signs. The pair of lobes gives a smooth closed immersion of turning number zero, since the second lobe retraces the polar angles in reverse order with negative radius. Its total length is
$$
 L_B=4\int_0^1(1-u^4)^{-1/2}\,du=P_0/\sqrt2.
$$
The last equality follows from the first component of $V$ in Section 1 of the linked proof. Consequently $U_B\le(9/2)L_B^2<8P_0^2$.

Along this curve the relations
$$
 X\cdot N=-k^3/27,\quad X\cdot T=k k_s/9,\quad
 F=5k^3/18,\quad F+c_B X\cdot N=0,\qquad c_B=15/2
$$
hold on both lobes. Put $G=F-(E/L)k$. At every smooth closed curve the normal first variation of $U$ in direction $\eta N$ is $L\int G\eta\,ds$. Hence the scaling invariance of $U$ gives $\int G X\cdot N\,ds=0$, and its instantaneous rate along the free elastic flow is the functional
$$
                   \mathcal B(X)=-L\int G(F+c_B X\cdot N)\,ds .
$$
At the lemniscate $\mathcal B=0$, with the factor multiplying $G$ vanishing pointwise. The first variation of $\mathcal B$ at this curve is therefore
$$
           \delta_\eta\mathcal B=-L_B\int \eta\,(J_F+c_B J_X^*)G\,ds,
$$
where
$$
 \begin{aligned}
 J_F v&=v_{ssss}+\tfrac52 k^2 v_{ss}+5 k k_s v_s
             +(3 k_s^2+4k k_{ss}+\tfrac32 k^4)v,\\
 J_X^* v&=(2+kX\cdot N)v+(X\cdot T)v_s .
 \end{aligned}
$$
Here $J_F$ is the self-adjoint normal linearization of $F$, obtained by differentiating with $\delta k=\eta_{ss}+k^2\eta$ and $\delta\partial_s=k\eta\partial_s$. The second operator is adjoint to $\eta\mapsto\eta-(X\cdot T)\eta_s$, the linearization of $X\cdot N$.

At a simple zero of $k$, the explicit differential relations above give
$$
 J_F k=60 k+O(k^5),\quad J_X^*k=3k+O(k^5),\quad
 J_F(k^3)=O(k^3),\quad J_X^*(k^3)=O(k^3).
$$
For example $k_{ssss}=-(4/3)k k_s^2+(4/27)k^5$, and in a coordinate $s$ centered at the zero, $k(s)=k_s(0)s+O(s^5)$. Thus
$$
        (J_F+c_B J_X^*)G=-\tfrac{165}{2}(E/L)k+O(k^3)
$$
is not identically zero. Take $\eta=-(J_F+c_B J_X^*)G$. The variation is strictly positive. A sufficiently small positive displacement $X+\epsilon\eta N$ therefore has $\mathcal B>0$, preserves immersion and turning number, and still satisfies $U<8P_0^2$. On a short interval of its smooth free elastic flow both strict inequalities persist. Equation (1) proves strict increase of $\mathcal Q$ there.

Finally, the $n$-fold traversal of this evolving curve remains a smooth free elastic flow, of the same turning number zero. Every convolution on the periodic lift is unchanged and the one-period integrals are multiplied by $n$. Thus $\mathcal Q$ and its time derivative are multiplied by $n$. This proves the assertion at arbitrarily large levels.

## A constraint on the type of critical estimate

Even the round expanding circle precludes a finite full-time integral of $D_1=\int a F^2\,ds$ for the radius $a$ defined by $a^2(v_a*e)=1$, where $v(u)=(1+|u|)^{-20}$ and $v_a=a^{-1}v(\cdot/a)$. Indeed $a$ is a fixed multiple of the radius $R$, $D=\pi/(2R^5)$, and $R(t)^4=R(0)^4+2t$, so $D_1$ has divergent integral. In contrast a bound on $\sup_r r\int_0^\infty\int_{\{A_r\le C\}}F^2\,ds\,dt$ is compatible with the circle. For that solution $A_r=r^2/(2R^2)$, so the relevant energy loss begins at radius at least $r/\sqrt{2C}$ and is bounded by $\pi\sqrt{2C}/r$.
