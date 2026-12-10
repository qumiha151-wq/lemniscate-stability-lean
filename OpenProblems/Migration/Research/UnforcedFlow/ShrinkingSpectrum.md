# Short-time identification of smooth angular trajectories

Let $X_H=\ell^1(\mathbb Z;C([0,H];\mathbb C))$. For every $x\in X_H$, restrict each coordinate to the actual shorter interval $[0,a]$, obtaining $x|_{[0,a]}\in X_a$. The varying-interval norm is continuous in $a\in[0,H]$, and

$$
\lim_{a\downarrow0}\lVert x|_{[0,a]}\rVert_{X_a}
=\sum_{n\in\mathbb Z}|x_n(0)|.
$$

The proof writes $s=au$ on a fixed parameter interval $0\le u\le1$. For each coordinate, $a\mapsto[u\mapsto x_n(au)]$ is continuous in the uniform norm. Its norm equals the true restriction norm, including at $a=0$, and is dominated by $\|x_n\|_{C([0,H])}$. The summable majorant gives continuity of the full sum.

For any radius $R$ strictly above the initial $\ell^1$ norm, a positive common interval makes the restricted trajectory norm less than $R$, the Picard map preserve the closed ball, and its Lipschitz constant strictly less than one. The estimates hold for every shorter positive interval as well.

Restriction commutes with the heat term, Fourier convolution, the nonlinear angular forcing and the time integral. Thus a fixed trajectory automatically restricts to a fixed trajectory with the same datum. Two such trajectories, even on slabs of different lengths, agree on some common positive interval. This also identifies the actual angular fields of two smooth slabs whenever their respective Fourier trajectories satisfy the physical fixed-point law; the Fourier inversion theorem recovers the angles pointwise. For a single smooth slab, any prescribed initial margin yields a short interval on which its actual spectrum is the unique Picard fixed point in that ball.
