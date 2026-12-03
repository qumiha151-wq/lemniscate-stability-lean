# A parameter-free sixth-order test for smooth similarity profiles

Let $X:\mathbb R\to\mathbb R^2$ be a smooth unit-speed curve with nonconstant signed curvature $k$. Write

$$
F=k''+k^3/2,\qquad f=k^2,\quad g=k',\quad h=kF''-k'F'+k^3F,\qquad
D=fg'-f'g,
$$

and form the $3\times3$ determinant

$$
W=\det\begin{pmatrix}
f&g&h\\ f'&g'&h'\\ f''&g''&h''
\end{pmatrix}.
$$

The curve is a similarity profile with positive dilation, about some fixed center, if and only if

1. $W=0$ along the whole curve.
2. At one point $D\ne0$ and $(hg'-h'g)/D>0$.

These conditions use derivatives of signed curvature up to order six. They require no trial value of the center, dilation, or rotation. At the anchor in condition 2 the unique dilation and angular rate are

$$
a=(hg'-h'g)/D,\qquad b=(fh'-f'h)/D .
$$

The same criterion applies to a smooth closed immersion by taking its periodic arclength lift. It recognizes whether a given curve is a soliton. Finding all spatially closed returns of the resulting physical flow remains a separate problem.

## Kernel-checked test for a prescribed curvature

For a smooth nonconstant periodic signed curvature, Lean proves a finite-derivative recognition theorem with the following explicit additional test at each point. Put $J_i=(f^{(i)},g^{(i)})$. Either two of $J_0,\ldots,J_4$ are linearly independent, or $k=k'=k''=0$ and $k'''\ne0$. The regular rows use at most five derivatives of curvature. At a triple inflection the determinant of $J_2,J_6$ is $-20(k''')^3$, so the test there uses the first three derivatives. The determinant $W$ above uses at most six.

Together, the vanishing of $W$, the pointwise test, and the positive-rate anchor are necessary and sufficient for the given curvature to be that of a periodic positive-dilation similarity support. With positive period $L$ and $\int_0^L k\,ds=2\pi m$ for an integer $m$, Lean constructs a smooth periodic unit-speed immersion, proves that its curvature equals the input, and verifies its similarity equation about a fixed center. The anchor and pointwise tests involve derivatives of the given curve alone. [Formal recognition and curve construction](../../SolitonClassification/SixthOrderCurvatureTest.lean) · [Global coefficient recovery](../../SolitonClassification/GlobalRowsFit.lean) · [Kernel verification](SixthOrderVerification.json)

Lean also proves the two-condition statement at the start for every smooth nonconstant periodic curvature. The continuation argument derives the pointwise rank wherever it is needed. The formal result allows a period of zero, so it characterizes whole-line supports as well. The closing theorem uses a positive period and integral total turning. [Smooth single-anchor recognition and closed immersion](../../SolitonClassification/SmoothAnchorRecognition.lean) · [Continuation across an inflection](../../SolitonClassification/StressGermContinuation.lean) · [Kernel verification](SmoothAnchorVerification.json)

## A smooth determinant lemma

For smooth real functions $f,g,h$ on an interval, let the numbered rows be $(f^{(i)},g^{(i)},h^{(i)})$. If the determinant of rows $0,1,2$ vanishes identically, every determinant of three numbered rows vanishes identically.

First consider an open interval on which $D\ne0$. Fit $h=A f+B g$, $h'=A f'+B g'$ pointwise by the displayed fractions. The determinant equation gives $h''=A f''+B g''$. Differentiating the first two fit identities and subtracting their successor identities gives $fA'+gB'=f'A'+g'B'=0$. Thus $A'=B'=0$, and every three-row determinant vanishes there.

Next consider an open interval where $D$ vanishes identically and $f$ is nonzero. Here $(g/f)'=0$, so $g$ is locally a constant multiple of $f$ and the first two columns of every derivative submatrix are dependent. On an open interval where $f$ vanishes identically, its whole column vanishes. The union of the open regions just examined is dense. Indeed, every test interval either contains a point with $D\ne0$ or has $D\equiv0$, and in the latter case either it contains a nonzero point of $f$ or $f\equiv0$. Continuity of each determinant finishes the proof.

A consequence holds even where $D$ itself vanishes. If two rows $(f^{(i)},g^{(i)})$ and $(f^{(j)},g^{(j)})$ are independent at a point, they remain independent nearby. Fit $A,B$ with these rows. Vanishing of every three-row determinant implies $h^{(n)}=A f^{(n)}+B g^{(n)}$ there for every $n$. Using $n=i,j,i+1,j+1$, differentiation again forces $A'=B'=0$. In particular the original functions satisfy $h=Af+Bg$ with constant coefficients in a neighborhood of the point. This lemma uses only smoothness; global linear dependence for arbitrary smooth triples would require additional hypotheses.

## From one anchor to the entire curve

Necessity follows from the physical scalar identity $h=af+bg$. The two measurement directions are independent at some point of every open interval of a nonconstant positive-dilation physical profile by the curvature measurement theorem.

For sufficiency, at the anchor $D\ne0$ implies $k\ne0$. The determinant lemma gives constant parameters $a,b$ satisfying $h=ak^2+bk'$ on a neighborhood. On that neighborhood set $H=(F'+b)/k$. The scalar identity gives $H'=a-kF$. Consequently the functions $k,v=k',F,H$ solve the autonomous stress system

$$
k'=v,\qquad v'=F-k^3/2,\qquad F'=kH-b,\qquad H'=a-kF .
$$

The linear change $p=(-aF-bH)/(a^2+b^2)$ and $q=(-bF+aH)/(a^2+b^2)$ gives the physical support ODE. Start its unique complete trajectory from the anchor. The energy estimates proving existence are in the eight-jet theorem. Denote its curvature by $\tilde k$. It agrees with $k$ on an open interval.

Let $E$ consist of points at which the germs of $k$ and $\tilde k$ coincide. This set is open. At a point $t$ in its closure, every derivative of $k$ equals that of $\tilde k$: the derivatives are continuous and agree on $E$. Applied to the reference profile, the eight-jet theorem gives two independent rows of $(f^{(i)},g^{(i)})$ at $t$. They have the same values for $k$. The determinant lemma therefore gives constant coefficients $A,B$ for $k$ through a neighborhood of $t$, and the same two independent equations at $t$ imply $A=a$, $B=b$.

If $k(t)\ne0$, reconstruct $H=(F'+b)/k$ at once. If $k(t)=0$, the reference curvature has a zero of some order $m\le3$. Its matching jet gives the same order for $k$; in particular $k$ is nonzero on each nearby punctured side. The numerator $F'+b$ has a zero of order at least $m$, since its derivatives at $t$ match those of $\tilde k\tilde H$. By the Taylor formula with integral remainder one can write

$$
k(s)=(s-t)^m U(s),\qquad F'(s)+b=(s-t)^m V(s)
$$

with $U,V$ smooth and $U(t)\ne0$. Hence $H=V/U$ extends smoothly through $t$, and $H(t)=\tilde H(t)$ by its leading coefficients. The equality $H'=a-kF$ on the punctured interval extends by continuity. The stress state and the reference state thus solve the same smooth ODE with identical data at $t$. Uniqueness implies equality of their germs, so $t\in E$. This proves $E$ is closed. Connectedness gives $E=\mathbb R$.

Finally choose the rigid placement of the recovered support curve to agree with $X$ at the anchor with the same tangent. Equality of curvature and the Frenet equations imply equality everywhere. The expansion center in that placement is fixed.
