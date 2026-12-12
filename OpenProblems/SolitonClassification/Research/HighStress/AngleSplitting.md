# Two distinct profiles with the same rotation and inflection count

Use $P,\gamma,c,\omega,h,t_*$ and the notation of [SelectedEccentricity.md](SelectedEccentricity.md). Put
$$
 z(t)=\frac{(1-t^2)^2}{4t^2},\qquad
 D=\frac{2h+14\gamma^3}{3},\qquad
 B=c\left(\frac{23}{36}-\frac74\gamma^2\right),\qquad
 K=\frac{\pi^2}{4P^2\omega^3\sqrt c}=\frac{3\pi}{32\gamma}.
$$
The last identity uses $P^2\gamma=8\pi$, $c=3\gamma$, $\omega^2=\gamma/3$.

**Period angle.** On every compact subinterval of $0<t<1$ the reflected pure expanders in Section 4 of that proof form a smooth family for every large integer $j$. Their least support period contains $2j$ simple inflections. Its tangent rotation $\alpha_j(t)$ satisfies, uniformly in value and first derivative,
$$
       j^2\left(\frac{\alpha_j(t)}{\pi}-1\right)
       \longrightarrow F(t)=K(1+z(t))(-D+Bz(t)).                       \tag{1}
$$
Indeed impose only the first endpoint equation $x(jP/2)=0$, choosing $H_j(t)$ as there. Transversality is uniform on each such compact interval. Reflection about the far endpoint still gives a support return with $\alpha_j=2\psi_{\rm end}$, even when this angle differs from $\pi$. The previous primitivity argument works unchanged since the limiting stress is nonconstant. The initial corrected quantity $\mathcal C$ is real, and at the far endpoint it equals $e^{i\alpha_j}$ times a real number tending to $-c(1-t^2)$. Formula (10) of that proof therefore gives
$$
 \frac{\alpha_j/\pi-1}{\varepsilon^2}\ \longrightarrow\
 \frac{\mathscr Q(cz(t))}{4\omega\sqrt c\,t^2},
 \qquad
 j\varepsilon=\frac{2H_j}{P}\ \longrightarrow\ \frac{\pi(1+t^2)}{2P\omega}.
$$
Here one uses the smooth inverse of sine near $\alpha_j=\pi$, so the limits hold also in first derivatives. Multiplication yields (1).

**Two roots.** We have $0<B<D$. Positivity of $B$ was proved in the preceding paper. For the strict upper bound use the positive definite matrix of moments of $1,u,u^2$ with weight $u$. Its definiteness follows because $u$ takes every value in $(0,1)$ on a monotone arc. The moment recurrence there gives
$$
 0<\det\begin{pmatrix}
 \gamma&1/3&3\gamma/5\\ 1/3&3\gamma/5&5/21\\ 3\gamma/5&5/21&7\gamma/15
 \end{pmatrix}=\gamma\left(\frac8{125}\gamma^2-\frac{88}{6615}\right).
$$
Thus $\gamma^2>275/1323>23/119$ and $D-B=2h/3+\gamma(119\gamma^2-23)/12>0$. As $z$ decreases from infinity to zero, the quadratic in (1) has an interior minimum. For every
$$
               -\frac{K(D+B)^2}{4B}<d<-KD
$$
the equation $F(t)=d$ has two simple roots in $(0,1)$.

[Lean quadratic calculation](../../SolitonClassification/AngleSplit.lean) · [Kernel audit](EllipseVerification.json). These verify the scalar two-root argument given the moment conditions. The construction on the physical flow remains a written proof.

**Closed profiles.** Choose any such $d$ and let $q_j$ be an odd positive integer nearest $j^2/|d|$. Then $-j^2/q_j\to d$. By (1), for every large $j$ there are two parameters approaching the two distinct roots and giving the identical angle
$$
      \alpha_j=\pi(1-1/q_j)=2\pi\,\frac{(q_j-1)/2}{q_j}.
$$
The fraction is reduced. Each first closed period consists of $q_j$ least support periods and has turning number $(q_j-1)/2$ and exactly $2j q_j$ simple inflections. Their ratios $\min|S|/\max|S|$ approach the two distinct squared axis ratios, so the profiles are inequivalent even under similarities, reparametrization and reversal. Indeed $|S|^2=k^4/4+(k')^2$ changes by a common scale factor under a similarity.

More generally any prescribed axis ratio $0<t<1$ occurs as a limit of closed pure expanders on bounded intervals of scaled arclength. At every regular point of $F$ one can choose parameters approaching it with $\alpha_j/(2\pi)$ rational by (1) and density. The unique critical point is covered by a diagonal sequence of regular points. The limiting position is the ellipse of semiaxes $\sqrt c$ and $\sqrt c\,t$ by the averaging and reflections. This statement is local in scaled time. If the reduced denominators tend to infinity, the images over the **entire** closed periods instead converge in Hausdorff distance to the annulus $\sqrt c\,t\le |Y|\le\sqrt c$, since they consist of equally spaced rotations of a support arc approaching half the ellipse.
