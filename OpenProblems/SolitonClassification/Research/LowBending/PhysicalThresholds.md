# Physical curvature and the two sign masses

For a smooth free-elastic flow slice with signed turning number $+1$ or $-1$ and normalized bending $U=L\int k^2\,ds$, the Lean theorem proves

$$
4\pi^2<U\le4\pi^2+47\quad\Longrightarrow\quad
E\int kF\,ds<L\int F^2\,ds.
$$

Here $E=\frac12\int k^2\,ds$ and $F=k_{ss}+k^3/2$. The right-hand inequality is exactly $U'<0$ on an evolving free-elastic curve. On a similarity profile the normalized product stays constant. Hence every such once-turning profile with $U\le4\pi^2+47$ is a once-covered circle. The Lean entry takes the closed Frenet curve, physical similarity equation, turning and energy as input. [Native curve rigidity](../../SolitonClassification/JointOneTurnRigidity.lean)

To see how the cap arises, normalize $L=1$, orient positively, and write $u=k-2\pi$, $V=\int u^2$, $Q=\int (u')^2$, $I_4=\int u^4$. At any slice with $U'\ge0$ and $V\le47$, the force-ball estimate tested on $8\pi-k$ requires $Q+(6/5)(2\pi)^2V\le I_4/2$. Combining it with $3I_4^2\le V^3Q$ gives $V^2\ge(288/5)(2\pi)^2>47^2$ whenever $V,Q>0$. Lean proves the result with the actual period, without requiring normalized coordinates. [Force estimate](../../SolitonClassification/PhysicalJointForceTest.lean) and [strict product inequality](../../SolitonClassification/PhysicalJointThreshold.lean)

Lean also proves the stronger interpolation inequality used at defect 74. For any continuously differentiable, mean-zero periodic function $u$, let $V_\pm=\int (u_\pm)^2$. Then

$$
3\left(\int u^4\right)^2\le(V_+^3+V_-^3)\int (u')^2.
$$

The proof cuts at a zero obtained by Rolle's theorem and differentiates the squares of the positive and negative parts. The test function is $H_+u_+-H_-u_-$, where $H_\pm$ are centered primitives of $u_\pm^2$. The cross term vanishes identically. This argument allows arbitrary zero sets, including zeros where $u'\ne0$. The sharp Nash inequality and the closed-tangent Fourier estimate in the [defect-74 proof](OneTurnThreshold.md) still require geometric formalization. [Periodic split fourth moment](../../SolitonClassification/SplitFourthMoment.lean)

There is also an elementary lower bound $U\ge\pi^4$ for smooth closed curves of turning number zero. Their unit tangent has a real periodic lift of its angle. Subtract its arclength average to obtain $f$. Closure gives $\int \cos f=0$. The function $x^2+\pi\cos x$ has global minimum $\pi^2/4$ at $x=\pm\pi/2$. On $0\le x\le\pi/2$, its derivative is nonpositive by concavity of sine above its chord, while on $x\ge\pi/2$ its derivative is nonnegative since $\sin x\le1$. Integrating the resulting pointwise inequality and applying periodic Wirtinger gives

$$
L\int k^2\,ds=L\int |f'|^2\,ds
\ \ge\ \frac{4\pi^2}{L}\int f^2\,ds\ \ge\ \pi^4.
$$

Thus the defect-47 rigidity conclusion also holds without first specifying the turning number. Turning numbers of absolute value at least two cost $16\pi^2$ by Cauchy–Schwarz. The new Lean rigidity entry in this package still takes the single-turn condition as an input.
