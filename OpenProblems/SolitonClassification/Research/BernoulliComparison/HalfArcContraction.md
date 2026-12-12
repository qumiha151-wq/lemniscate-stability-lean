# A contraction criterion for a returning arc of a pure expander

Normalize the dilation coefficient of a pure planar expander to one. Consider a smooth arc from the origin back to the origin, with $k>0$ on its interior, $k=0$ at its endpoints and simple curvature zeros there. Write $F=k_{ss}+k^3/2=-X\cdot N$ and let $T$ be its total turn. The letter $s$ in this first formula denotes arclength. In the rest of the proof use the rescaled tangent angle $x=\pi\theta/T$, and abbreviate
$$
 s=\sin x,\quad y=\cos x,\quad \Omega=T/\pi,\quad
 \mu=\Omega^2-9/4,\quad c=\Omega^2-1.
$$
Define the reference functions on $[0,\pi]$ by
$$
 E_*=A_0 s,\quad k_*=\sqrt{2E_*},\quad F_*=B_0 s^{3/2},
 \qquad A_0^2=\frac{2\Omega^4}{3c},\qquad
 B_0=\sqrt2 A_0^{3/2}\frac{c}{\Omega^2}
$$
with positive constants. Set $E=k^2/2$, $f=E/E_*$ and $g=F/F_*$.

**Theorem.** If $-1/2\le\mu\le3/20$ and $f\ge1/2$ throughout the open arc, then $T=3\pi/2$ and $f=g=1$ identically. Thus the arc is the Bernoulli leaf. There is no assumed force sign, upper bound on $f$ or symmetry.

The reference $A_0$ is fixed by the formulas above, independently of any auxiliary comparison function used to obtain the lower bound for $f$. For example, with $z=\Omega^{-2}\in[5/12,53/100]$ and $\alpha=3-4/(3z)$, the possible auxiliary choice $A^2=(10+\alpha)/(12(1-z)^2)$ satisfies
$$
       A/A_0=\sqrt{(10+\alpha)/(10-6\alpha)} .
$$
For the alternative choice $A^2=(5/3+\alpha/5)/(2(1-z)^2)$ the ratio is instead $\sqrt{(5/3+\alpha/5)/(5/3-\alpha)}$. In both cases $|E-A s|\le M A s$ implies $f\ge (1-M)A/A_0$.

## The equations and a bound for the force

In tangent angle the equations are
$$
 E_{\theta\theta}+E=F/k,\qquad F_{\theta\theta}+F=1/k.
$$
The second equation follows from $F_\theta=X\cdot T_{\rm tan}$, where $T_{\rm tan}$ is the unit tangent. Substitution gives, with primes in $x$,
$$
 (s^2 f')'=c s^2(g/\sqrt f-f),\qquad
 (s^3 g')'=\tfrac34s(f^{-1/2}-g)-\mu s^3 g .                     \tag{1}
$$
At either simple centered inflection, with inward arclength $u$ and $Q$ the projection of $X$ onto the inward tangent, the equations are
$$
  k_{uu}=F-k^3/2,\qquad F_u=kQ,\qquad Q_u=1-kF.
$$
Here $k,F$ retain the signs from the original orientation. At the right endpoint the changes of sign in the derivative and the tangent projection cancel. The data are $k=F=Q=0$ and $k_u=p>0$. The equations give $k=pu+O(u^5)$, $F=pu^3/3+O(u^7)$ and inward angle $pu^2/2+O(u^6)$. The regular analytic system is invariant under simultaneous reversal of $u,k,F,Q$. By uniqueness $k,F,Q$ are odd and the inward angle is even in $u$. Consequently $f,g$ extend smoothly to the endpoints. After cancellation their expressions are analytic functions of $u^2$, itself an analytic function of the inward angle. The displayed orders eliminate the linear terms in $u^2$, giving $f',g'=O(s)$.

On $0<x\le\pi/2$ the function $Y=s^{3/2}g$ solves
$$
 Y''+\Omega^2Y=\tfrac34s^{-1/2} f^{-1/2},\qquad Y(0)=Y'(0)=0.
$$
Its Green kernel $\sin(\Omega(x-t))/\Omega$ is positive for $0<t<x\le\pi/2$, as $\Omega<2$. The forcing is integrable at zero, so variation of constants applies by starting at a positive point and passing to zero. Thus $g>0$ on this half, and reversal gives the same on the other half. Put $m=1/2$. With $\widehat Y=s^{3/2}$,
$$
 (\sqrt m Y-\widehat Y)''+\Omega^2(\sqrt m Y-\widehat Y)
 \le -\mu s^{3/2}.
$$
The same kernel is bounded above by $x-t$. Using $\sin t\le t$ and $x/\sin x\le\pi/2$ we obtain
$$
 \int_0^x(x-t)(\sin t)^{3/2}dt\le\tfrac4{35}x^{7/2}
 \le\tfrac35(\sin x)^{7/2}.
$$
The last numerical inequality follows from $\pi<22/7$. Consequently, on the whole arc,
$$
                   0<g\le K/\sqrt m,\qquad K=1+\tfrac35(-\mu)_+.       \tag{2}
$$

## Symmetry from a determinant

We have $F_*/k_*=\rho s$, with $\rho^2=2c/3$. Throughout this parameter range $\rho K<1$. For $\mu\ge0$ this follows from $c\le7/5$. For $t=-\mu>0$,
$$
 6\rho^2K^2=(5-4t)(1+3t/5)^2\le5+2t-3t^2<6.
$$
Hence $0<F/k\le \rho K/m<2$.

Compare the arc with its reversal $(\widetilde E,\widetilde F)(x)=(E,F)(\pi-x)$ and put $u=E-\widetilde E,\ v=F-\widetilde F,\ b=2/(k\widetilde k(k+\widetilde k))$. In the original turn variable,
$$
 (v u_\theta-u v_\theta)_\theta
       =v^2/k+b u^2-b\widetilde F u v.                               \tag{3}
$$
One can interchange both arcs at each point on the right, since the left side is unchanged. Use the ordering $\widetilde k\le k$. Since $\widetilde F^2<4\widetilde k^2\le2\widetilde k(k+\widetilde k)$, this quadratic form is positive definite. At both endpoints the determinant tends to zero, since $E,F$ vanish and their first angular derivatives are bounded. It follows that $u=v=0$ throughout. In particular $f'(\pi/2)=g'(\pi/2)=0$.

## A differentiated system on the half arc

On $[0,\pi/2]$ let $A=-f'$, $G=g'$ and $V=s^{5/2}G$. Differentiating (1) gives
$$
 \begin{aligned}
 (\mathcal L-\gamma) A&=cG/\sqrt f,
 &\mathcal L A&=-A''-2\cot x\,A'+2\csc^2 x\,A,\qquad
 \gamma=c(1+g/(2f^{3/2})),\\
 V''+(\mu+1/4)V&=\sqrt s\left[\tfrac38 A/f^{3/2}-2\mu s y\,g\right].
 \end{aligned}                                                        \tag{4}
$$
For the second line, first divide the second equation of (1) by $s$ and then differentiate. The result before removing the first derivative is
$$
 s^2G''+5syG'+[15/4+(\mu-6)s^2]G=\tfrac38 A/f^{3/2}-2\mu s y\,g.
$$
Here $A(0)=A(\pi/2)=G(0)=G(\pi/2)=0$ and $V(0)=V'(0)=0$. Moreover (2) gives
$$
               \gamma\le c(1+2K)\le 21/5.
$$
For $\mu<0$ use $(5/4-t)(3+6t/5)\le15/4$ with $t=-\mu$.

Choose $\sigma=1$ if $\mu\ge0$ and $\sigma=-1$ otherwise. Write
$$
         a=\sup_{0<x\le\pi/2}(\sigma A)_+/s,\qquad
         b_1=\sup_{0<x\le\pi/2}(\sigma G)_+/s.
$$
These quantities are finite by the endpoint expansions. The Green kernel of $V''+(\mu+1/4)V$ with zero initial data is positive and at most $(6/5)(x-t)$ on this half interval. This follows from the sine formula when $\mu+1/4>0$, and from the linear formula at zero. If $\lambda=\sqrt{-\mu-1/4}>0$, then $\lambda\le1/2$ and $\sinh z/z\le\sum_{j\ge0}(z^2/6)^j\le6/5$ for $0\le z\le\pi/4<1$. The second forcing term of $\sigma V$ is nonpositive. Using the preceding integral bound and (4) yields
$$
                     b_1\le \tfrac38 m^{-3/2}\tfrac65\tfrac35\,a
                                  =\tfrac{27\sqrt2}{50}\,a .           \tag{5}
$$

## A polynomial barrier and the contraction

Take
$$
                 P=s(2y-y^2+y^3/4).
$$
Since $2y-y^2+y^3/4$ is increasing on $[0,1]$, we have $0<P\le5s/4$ in the interior. The function $P$ vanishes simply at both endpoints. Using $\mathcal L(s\,q(y))=s[-(1-y^2)q''(y)+5yq'(y)+3q(y)]$ gives
$$
     (\mathcal L-21/5)P
       =s\left[2+y(61/10-54y/5+99y^2/20)\right]\ge2s .                 \tag{6}
$$
The quadratic has negative discriminant and positive leading coefficient. From (4) and (6),
$$
          \sigma A\le \frac{c\,b_1}{2\sqrt m}\,P .
$$
For detail, let $w$ be the left side minus the right. Then $(\mathcal L-\gamma)w\le0$ and $w$ vanishes at both endpoints. The ratio $q=w/P$ extends smoothly through them. Multiplication by $s^2P$ transforms the differential inequality into
$$
            -(s^2P^2 q')'+s^2P(\mathcal L-\gamma)P\,q\le0 .
$$
Multiply by $q_+$ and integrate. The boundary term vanishes and both integrals are nonnegative. Strict positivity of the potential on the interior forces $q_+=0$.

It follows that $a\le(7\sqrt2/8)b_1$. Together with (5) this gives $a\le(189/200)a$, hence $a=b_1=0$. If $\mu\ne0$, then the forcing of $\sigma V$ in (4) is strictly negative throughout the interior, so $\sigma V(\pi/2)<0$, a contradiction. If $\mu=0$ repeat with $\sigma=-1$. It follows that $A=G=0$. The constant equations in (1) give $g=f^{3/2}=f^{-1/2}$, hence $f=g=1$ and $\Omega=3/2$ as claimed.

For a direct reconstruction, at $\Omega=3/2$ the formulas reduce to $k^2=3p\sin(2\theta/3)$ with $p=\sqrt{6/5}$. Differentiation in arclength gives $k_{\rm arc}'=p\cos(2\theta/3)$. Place the initial unit tangent on the real axis. The derivative in arclength of $(k/p)e^{i\theta/3}$ is then $e^{i\theta}$, and the initial point is the origin. Thus $X=(k/p)e^{i\theta/3}$. Its polar equation is $|X|^2=(3/p)\sin(2\arg X)$, the claimed Bernoulli leaf.

This is an analytic proof. The contraction argument and its parameter estimates have no dependence on a shooting calculation.
