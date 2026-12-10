# Initial angular errors in the actual arclength coordinate

Let $\theta$ be the reference trigonometric polynomial with 500 modes and both dyadic corrections in its definition. The tangent of the exactly closed curve also uses its mean $g=\langle e^{i\theta}\rangle$. After the half-turn and the change to uniform arclength labels, the initial phase is

$$
f(x)=p(x)+\arg\big(1+g e^{-ip(x)}\big),\qquad p(x)=\theta(L(x))+\pi.
$$

Here $L(x)$ denotes the material parameter corresponding to the normalized arclength label $x$. On $0\le x\le2\pi$, the theorem gives

$$
|f(x)-(\theta(x)+\pi)|\le3\times10^{-29},\qquad
|f'(x)-\theta'(x)|\le10^{-26}.
$$

The material curve, its original period, and its actual initial position are the inputs. The angle $f$ equals the initial normalized phase in every forward realization of this reference. These bounds account for the mean subtraction and the change of labels. [Initial angular estimates](../../Migration/ReferenceLaunchPhaseBounds.lean)

For any complex displacement of norm $d<1$, the straight path from $1$ to the residual factor stays in the right half-plane. Integrating the logarithmic derivative bounds the change of argument by $d/(1-d)$. Differentiating in the raw angle gives the same bound for the derivative error. The exact coefficient tables also give $|\theta'|\le1200$ and $|\theta''|\le250000$ on the full line. Applying these bounds to the certified arclength displacement and derivative estimates gives the two inequalities above. [Projection factors](../../Migration/ProjectedAngleError.lean) · [Integer mode sums](../../Migration/ReferenceModeBounds.lean) · [Trigonometric derivative bounds](../../Migration/ReferenceSlopeBounds.lean) · [Initial arclength estimates](../../Migration/ReferenceArclengthCertified.lean)
