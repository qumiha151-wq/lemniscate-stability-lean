# A universal pitch bound for closed free-elastic similarity profiles

> The [explicit elementary bound](../Pitch/README.md) now supplies a complete Lean proof of the universal ratio bound below. The further high-stress statements remain separate.

> The boundedness and pitch decay assertions also follow from a [quantitative proof in Lean](../Decay/README.md) which avoids taking subsequences.

**Theorem.** There is a finite absolute constant $B$ such that every smooth closed noncircular free-elastic similarity profile with dilation $a>0$ and angular coefficient $b$ satisfies
$$
                         |b|/a\le B .
$$
No bound on bending, period, winding or number of crossings is imposed. Moreover, after scaling to $a=1$, all such profiles with $|b|\ge\delta>0$ lie in one bounded set of the four support coordinates $(k,k',P,Q)$ depending only on $\delta$. Consequently every sequence of noncircular profiles escaping every compact set of these coordinates has pitch tending to zero. The theorem gives no numerical value of $B$ and permits long periods in bounded sets. Circles must be excepted because rotation about their center has no normal component.

The key is the angular momentum of the averaged elastic stress at large amplitude. Its derivative has a fixed sign for nonzero rotation. A second argument controls large position when the stress is bounded.

## Normalization and elementary identities

Translate the similarity center to zero. Choose spatial scale so that $a^2+b^2=1$, since both coefficients transform with the same inverse fourth power. Use oriented arclength, $T=X'$, $N=JT$, $T'=kN$, where $J$ is positive quarter rotation. Set
$$
 \begin{gathered}
 P=X\cdot N,\quad Q=X\cdot T,\quad D=aI+bJ,\qquad
 F=k''+k^3/2=-DX\cdot N,\quad G=DX\cdot T,\\
 S=(k^2/2)T+k'N .
 \end{gathered}
$$
Thus $D$ is orthogonal and
$$
 S'=FN,\quad F'=kG-b,\quad G'=a-kF,\quad
 F^2+G^2=|X|^2,\quad Q=aG-bF.                                      \tag{1}
$$
The argument applies to periodic support solutions as well. The reconstruction on the line may rotate by a fixed angle after each support period. All scalar expressions in (1) and $|S|$ are periodic.

Let brackets denote the arclength average over a period. Integrating $G'$ gives $\langle kF\rangle=a$. Also $(S\cdot X)'=FP+k^2/2$ and $(S\cdot JX-k)'=FQ$, so
$$
                      \langle F^2\rangle=\tfrac a2\langle k^2\rangle . \tag{2}
$$
For later use recall why one-signed curvature implies a circle. Cauchy–Schwarz gives $\langle k^2\rangle^2\ge2a$. For curvature of one sign, Jensen and (2) give
$$
 \langle k^2\rangle^3\le \langle k^3\rangle^2
 =4\langle F\rangle^2\le 2a\langle k^2\rangle .
$$
Equality forces constant curvature. Such a periodic orbit is a centered circle by (1).

## 1. Stress cannot diverge at nonzero normalized rotation

Suppose that for a sequence $|b|\ge\delta>0$ we have $A^2=\max |S|\to\infty$. Mark a maximum at zero, and take a subsequence on which the coefficients converge, using $a,b,D$ also for their limits. In particular $b\ne0$ in the limit. Write $R=|X(0)|$.

### 1.1. Excluding a frozen large position

First consider the fast coordinate $x=As$, and set
$$
 K=k/A,\quad V=k'/A^2,\quad W=S/A^2,\quad Z=DX/A^3,\quad
 f=-Z\cdot N,\quad g=Z\cdot T .
$$
The exact equations in $x$ are
$$
 K_x=V,\quad V_x=-K^3/2+f,\quad T_x=KN,\quad
 W_x=fN,\quad Z_x=DT/A^4,\quad f_x=Kg-b/A^4,\quad g_x=a/A^4-Kf .
$$
Here $|W|^2=K^4/4+V^2\le1$ with equality at zero. We claim $R/A^3\to0$.

If $R/A^3$ tends to a finite positive number, the fields converge along a subsequence on compact intervals to a bounded complete solution with $Z=Z_0\ne0$ constant. The function $W\cdot Z_0$ has derivative $-(Z_0\cdot N)^2$. Every limit by translation to either end of the line therefore has $Z_0\cdot N\equiv0$, since the bounded monotone function has a limit at that end. Compactness here follows directly from the bounded smooth system for $K,V,T$. In such a translated limit the tangent is constant, forcing $K=V=W=0$. Hence $W\cdot Z_0$ has limit zero at both ends and is constant, forcing $W=0$ also at the marked point. This is impossible.

The other possibility $d=R/A^3\to\infty$ is ruled out by a local estimate that will also be useful at bounded stress.

**Large position estimate.** In the fast equations replace $A^{-4}$ everywhere by any constant $\lambda\in[0,1]$. Assume $|K|+|V|\le C$ on $[-5,5]$ and $d=|Z(0)|\to\infty$. For some $\sigma=\pm1$, at zero
$$
      g=\sigma d+O(1),\qquad K=\frac{\sigma\lambda b}{d}+O(d^{-2}),
      \quad V=O(d^{-5/3}),\quad f=O(d^{-4/3}).                       \tag{3}
$$
To check this, $|Z|=d+O(1)$ and $f_x=O(d)$. Integrating $V_x=f-K^3/2$ over increments of length $d^{-1/2}$ gives $f=O(\sqrt d)$ on $[-4,4]$, so $g^2=|Z|^2-f^2$ gives the first bound with one fixed sign. In $y=d^{1/3}x$ we have
$$
     K_{yyy}-\sigma K=(g/d-\sigma)K
                       -(\lambda b+\tfrac32K^2 V)/d .
$$
If the right side is $O(d^{-p})$, then $K,K_y,K_{yy}$ have the same bound after shortening the interval by one unit of $x$ on each side. Indeed the first-order system for these three variables has three distinct eigenvalues satisfying $\nu^3=\sigma$. Their real parts have magnitude at least $1/2$. Integrate each diagonal component from the left for negative real part and from the right for positive real part. Initial contributions are at most a polynomial in $d$ times $e^{-d^{1/3}/2}$, by the displayed equations and the bounds already proved. The integral of each exponential kernel is bounded by two.

Apply this with $p=1$, obtaining $K=O(d^{-1})$. Subtract $\sigma\lambda b/d$ from $K$ and apply the same estimate with $p=2$ to the difference. Return to $x$ and use $V=K_x$, $f=K_{xx}+K^3/2$ to obtain (3). At the marked maximum this would give $|W(0)|\to0$. We have proved $R/A^3\to0$.

### 1.2. Averaging by elementary primitives

Write $w=|W|$, $e=W/w$, $u=K^2/(2w)$ and $v=V/w$ on any compact interval where the limiting stress is nonzero. Then
$$
       T=ue-vJe,\quad N=ve+uJe,\quad u^2+v^2=1,\quad u\ge0.
$$
In either slow time $\tau$ below, the fast coordinate is $x=\tau/\varepsilon$, with $\varepsilon\to0$, $f=O(\varepsilon)$ and $W$ uniformly Lipschitz on compact sets. No assertion will be needed at a zero of $W$. Dots indicate derivatives in $\tau$. The three elementary identities
$$
 \varepsilon\dot K=V,\quad \varepsilon(K^3)^{\cdot}=3K^2V,\quad
 \varepsilon(KV)^{\cdot}=w^2(1-3u^2)+Kf
$$
show that on each fixed subinterval the means of $v,uv,u^2$ converge to $0,0,1/3$. For instance divide the last equality by $w^2$ and integrate by parts. The derivatives of $w^{-1}$ and $w^{-2}$ are uniformly bounded on the interval.

For the mean speed, differentiate one more family of polynomials,
$$
 \varepsilon(K^{4j+1}V)^{\cdot}
 =K^{4j}\big[(4j+1)w^2-(4j+3)K^4/4+Kf\big].
$$
Division by $4^j w^{2j+2}$ gives limiting means $m_j$ for $u^{2j}$ with $m_0=1$ and $m_{j+1}=(4j+1)m_j/(4j+3)$. Uniform polynomial approximation of the square root on $[0,1]$ now gives a constant limiting mean $\gamma$ for $u$, where $1/3\le\gamma\le1$. An explicit approximation is given in [the high-stress limit](SmallPitchLimits.md).

These convergences of integrals persist after multiplication by continuous functions, by approximation with step functions and the uniform bounds. Uniformly convergent factors are also allowed. Since $e$ converges uniformly here, we may replace $T$ and $N\otimes N$ in the limiting integral equations by
$$
               \gamma e,\qquad M(e)=(I+e\otimes e)/3 .
$$
This is all the averaging required. [Lean moment identities](../../SolitonClassification/StressMoments.lean)

### 1.3. The intermediate scale

If $R/A\to\infty$ put $\tau=sR/A^2$, $Y=X/R$. In this coordinate
$$
 Y_\tau=(A/R)^2T,\qquad W_\tau=-(N\otimes N)DY .
$$
Here $\varepsilon=R/A^3\to0$ and $|Z|=\varepsilon|DY|$. Local uniform compactness gives a limit on the whole line with $Y=Y_0$ a constant unit vector. On the maximal open interval of nonzero limiting $W$ containing zero,
$$
                  W_\tau=-M(e)DY_0 .
$$
The scalar $W\cdot DY_0$ is bounded by one in absolute value and has derivative at most $-1/3$. Both ends of this interval must therefore be finite. By continuity $W$ vanishes at both ends, which contradicts strict decrease. Hence $R/A$ is bounded.

### 1.4. The angular momentum identity

Now take $\tau=s/A$ and $Y=X/A$. Then
$$
 Y_\tau=T,\qquad W_\tau=-(N\otimes N)DY,\qquad
 \varepsilon=A^{-2},\quad |Z|=\varepsilon|DY|.
$$
By the bound on $Y(0)$, $|Y_\tau|=1$ and the bound for $W_\tau$ on compact time intervals, pass to a locally uniform limit on the line. In the limit, wherever $w=|W|>0$,
$$
 Y_\tau=\gamma e,\qquad W_\tau=-M(e)DY,\qquad
 w_\tau=-\tfrac23 e\cdot DY .
$$
The substitution $B=W/\sqrt w$ removes the directional factor. Extend $B$ by zero at zero stress. It is continuous and $|B|^2=w\le1$. Where $B\ne0$,
$$
            Y_\tau=\frac{\gamma}{\sqrt w}B,\qquad
            B_\tau=-\frac{DY}{3\sqrt w}.
$$
The scalar $M=b\det(Y,B)$ is continuous on the entire line. Wherever $B\ne0$,
$$
                  3M'=-b^2|Y|^2/\sqrt w\le-M^2 .                       \tag{4}
$$

Here is a useful general observation. Any continuous real function on the line satisfying $3M'\le-M^2$ wherever $M\ne0$ vanishes. Fix $t$ and on $[t-h,t+h]$ maximize the square of $G(x)=(h^2-(x-t)^2)M(x)$. At a positive maximum of the square, the point is interior and $G'=0$. Hence $G^2\le-6(x-t)G$ and $|G|\le6h$. This also holds if the maximum is zero. Thus $h^2|M(t)|\le6h$ for every $h>0$.

Now $M\equiv0$. Since $b\ne0$, the equality in (4) forces $Y=0$ on the open set where $B\ne0$. There $Y_\tau\ne0$, a contradiction because $|B(0)|=1$. This proves the stress bound.
[Lean scalar lemma](../../SolitonClassification/StressRiccati.lean) · [Lean exclusion of rotation in the averaged system](../../SolitonClassification/StressAngular.lean)

## 2. The endpoint of pure rotation

We claim that a complete solution with bounded stress, $a=0$ and $|b|=1$ does not exist. The argument does not require periodicity. Define
$$
        H=b(S\cdot JX-k)=b(-k^2 P/2+k' Q-k),\qquad H'=-Q^2,
$$
using $F=-bQ$. At points with $|X|\to\infty$ apply (3) with unscaled variables, $\lambda=1$ and $d=|X|$. It gives $k=O(d^{-1})$, $Q=O(d^{-4/3})$, hence $H\to0$ along such points.

Consider either end of the line separately. If position is unbounded there, monotonicity and the preceding subsequence show that the limit of $H$ is zero. If position stays bounded there, then $H$ has a finite limit. Translate along that end and pass to a complete limiting solution using the bounded polynomial system for $k,k',P,Q$. On this solution $H$ is constant, hence $Q=0$. The equations $P'=-kQ$ and $Q'=1+kP$ force constant nonzero curvature, contradicting $F=-bQ=0$. Thus the bounded case is impossible. The limits of $H$ at both ends must be zero. Monotonicity forces $Q=0$ identically, giving the same contradiction.

## 3. A uniform bound for rotation relative to dilation

An unbounded ratio along noncircular profiles would give $a\to0$, $|b|\to1$ in unit-generator normalization. Section 1 bounds their stresses uniformly. Choose a curvature zero on each profile by the one-sign argument after (2). Position stays bounded at these marked points, since otherwise (3) with $\lambda=1$ gives $k=\sigma b/d+O(d^{-2})\ne0$. The unit-speed condition bounds position on each compact interval around the marked points. The equations then give a subsequence converging on compact sets to a complete bounded-stress solution with $a=0$, $|b|=1$. Section 2 rules this out.

Finally fix a positive lower bound on the pitch $|b|/a$. Both $a$ and $|b|$ are now bounded below in the unit-generator normalization. Section 1 bounds stress. At a maximum of the radius $R$ we have $Q=0$ and $|F|=aR$. If $R\to\infty$, this contradicts (3). Thus position is bounded as well. Returning to dilation one preserves these bounds since $a$ stays away from zero.

## Verification scope

This is an analytical research proof. The [Lean audit](StressVerification.json) covers the polynomial moment identities, the change of variables, and the rigidity theorem for the complete averaged system. The compactness arguments, passage from the geometric equation to that system and the large position estimate remain written arguments. The small-pitch estimates and the exponential estimate are separate written results.
