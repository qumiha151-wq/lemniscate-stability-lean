# Three curvature moments determine the circle equality case

Let a smooth planar similarity support have positive dilation rate $a$, arbitrary angular rate $b$, and positive arclength period $L$. Write $k$ for signed curvature, $p=X\cdot N$, $q=X\cdot T$, and $F=k''+k^3/2=-ap-bq$. Define the unnormalized period integrals $K=\int k$, $E=\int k^2$, and $C=\int k^3$.

For every noncircular support,

$$
(LE-K^2)(2aLE-C^2)>(2aL^2-KC)^2.
$$

Equality holds precisely for centered circles of either orientation, including all their covers. This gives a classification on the equality surface for every angular rate. It leaves open the classification of supports in the strict interior.

## Independence of the three functions

A periodic support with $F=mk+n$ and $m\ne0$ has constant curvature by the affine-force theorem. Suppose now that $F$ is constant but $k$ is nonconstant. The continuous curvature-force law gives $b=0$, whence $F=-ap$ forces constant $p$. The support equations give $kq=0$ and $q'=1+kp$. At a global maximum of the smooth periodic function $q^2$, its derivative is $2q(1+kp)=2q$. Thus the maximum is zero, so $q\equiv0$ and $kp=-1$. This implies constant curvature.

It follows that on every noncircular support the functions $1,k,F$ are linearly independent. An identically vanishing linear combination with a nonzero coefficient of $F$ would give an affine force law. If that coefficient vanishes, independence follows from the nonconstancy of $k$. By continuity and periodicity the integral of the square of each nontrivial combination is strictly positive.

## Evaluation

The physical identities are $\int kF=aL$, $\int F=C/2$, and $\int F^2=aE/2$. Hence the three functions have Gram matrix

$$
\begin{pmatrix}
 L&K&C/2\\ K&E&aL\\ C/2&aL&aE/2
\end{pmatrix}.
$$

If $V=LE-K^2$, $U=aL^2-KC/2$, and $Z=aLE/2-C^2/4$, then $V>0$ by applying independence to $Lk-K$. Applying it to $UK-VC/2-ULk+VL F$ gives $LV(VZ-U^2)>0$. The determinant inequality follows. For constant curvature $c$, the full support is the centered circle with $c^4=2a$, $v=q=0$, $p=-1/c$, and the displayed difference is zero.

Both the independence argument and the equality characterization use the actual periodic support equations. The corresponding Lean statements are `affine_residual_positive`, `momentDeterminant_pos`, and `momentDeterminant_zero_iff_circle`.
