# A single chord length and a single development scale detect fourth-root growth

Let $X$ be a smooth forward free elastic flow of closed immersed plane curves. Write $s$ for arclength, $T=X_s$, $k$ for signed curvature, $E=\tfrac12\int k^2\,ds$, $F=k_{ss}+k^3/2$ and $D=\int F^2\,ds=-E'$. At $t\ge1$ set $r=t^{1/4}$, and use the periodic lift where necessary. Define the dimensionless chord loss
$$
 C(t)=r^{-2}\int_0^L \big(r-|X(s+r)-X(s)|\big)\,ds .
$$
Then
$$
              L(t)=O(t^{1/4})\quad\Longleftrightarrow\quad
              \sup_{t\ge1}C(t)<\infty.
$$
The integral tests only chords of one chosen intrinsic length, and uses no spatial derivatives. This test fails on the [logarithmically faster examples for every turning number](../AllTurnLimits/README.zh.md).

There is a second equivalent test. At the same scale $\lambda=1/r$, take any seam and any initial angle, solve
$$
             \delta_s=k-\lambda\sin\delta,\qquad
             B(t)=\lambda\int_0^L(1-\cos\delta)\,ds .
$$
Then boundedness of $B$ is equivalent to the same length bound. One may minimize over the initial angle and seam, or make arbitrary choices at each time.

[Lean proofs of the two criteria](../DevelopmentLoss/README.zh.md) · [angle equation and transfer minimum](../TransferMinimum/README.zh.md)

## A record estimate

If $R(t)=t^{1/4}E(t)$ is bounded then $L(t)=O(t^{1/4})$: indeed $|L'|^2\le2ED=-(E^2)'$, and the secant inequality on dyadic intervals gives this by a geometric sum. Thus if the length bound fails, $R$ attains arbitrarily large first records with $R'\ge0$ and hence
$$
                  D\le E/(4r^4).
$$
At each such record dilate the curve by $1/r$, continuing to use the same letters for the rescaled data. Now $E=R$ and $D\le R/4$, and the chosen chord length and development parameter are both $1$.

We use the density estimate $(\max k^2/2)^3\le C_0 ED$ from the power bound. For completeness, put $M=\max |k|$. The stress $W=(k^2/2)T+k_sN$ obeys $W_s=FN$ and has magnitude $M^2/2$ at an absolute curvature maximum. On the following interval of length $\ell=\min(L,M^4/(256D))$ its variation is at most $M^2/16$. On this interval $\int k^2\ge cM^2\ell$. To see this, rescale arclength by $M$ and curvature by $1/M$. The resulting curvature $u$ starts at absolute value one, is Lipschitz with constant $9/16$, and $(u^4/4+u'^2)^{1/2}\ge7/16$. Thus the bound holds on an initial interval of rescaled length at most one. On every unit interval, $\max|u|$ is bounded below, since otherwise $|u'|$ would be bounded below by $1/3$ and have constant sign there. The Lipschitz estimate then gives a uniform lower bound for the integral of $u^2$ on each unit interval. If $\ell=L$, use also $E=\int(W-W(0))\cdot T\le L^{3/2}\sqrt D$. These facts prove the density estimate in both cases. In particular for $R\ge1$,
$$
 M\lesssim R^{1/3},\qquad
 \|k_s\|_2^2\le M^2R+\sqrt{2RD},\qquad
 \|T_{ss}\|_2^2=\int(k_s^2+k^4)\lesssim R^{5/3}.
$$
The middle bound follows by pairing $F$ with $k$ and integrating by parts.

## Chord loss

Let $A(s)=\int_0^1 T(s+h)\,dh$ and $d(h)=\int_0^L|T(s+h)-T(s)|^2\,ds$. By the variance identity and $|A|\le1$,
$$
 \int_0^1(1-h)d(h)\,dh=\int_0^L(1-|A|^2)\,ds\le2C(t).
$$
The translation triangle inequality gives $d(h)\le4d(h/2)$, so $\int_0^1d(h)\,dh\le32C(t)$. Also $d(1)\le2d(h)+2d(1-h)$ for all $h$. Consequently
$$
 \|T-A\|_2^2\le32C(t),\qquad \|A_s\|_2^2=d(1)\le128C(t).
$$
Integrating by parts,
$$
 2R=-\int T_{ss}\cdot(T-A)\,ds+\int T_s\cdot A_s\,ds
 \lesssim R^{5/6}\sqrt{C(t)}.
$$
Thus $C(t)\gtrsim R^{1/3}$ at all such records. The converse follows at once from $C(t)\le L(t)/r$ in the original units.

## Development loss

In rescaled units $(\sin\delta)_s=k\cos\delta-\sin\delta\cos\delta$. Use this identity in the second term of $k^2=k^2(1-\cos\delta)+k^2\cos\delta$. Since $\sin^2\delta\le2(1-\cos\delta)$, integration by parts gives
$$
 2R\le M^2 B(t)+\sqrt{2B(t)}(\|k_s\|_2+\sqrt{2R})+2M .
$$
The endpoint term is allowed for every seam and initial angle. Hence $B(t)\gtrsim R^{1/3}$ at sufficiently large records. Conversely $B(t)\le2L(t)/r$.

To see its transfer interpretation, let $\theta$ be a tangent angle and let $Z$ solve
$$
 Z_s=\frac{\lambda}{2}
 \begin{pmatrix}\cos\theta&\sin\theta\\\sin\theta&-\cos\theta\end{pmatrix}Z,
 \qquad |Z(0)|=1 .
$$
Writing $\alpha=2\arg Z$ and $\delta=\theta-\alpha$ gives $\alpha_s=\lambda\sin\delta$, $(\log|Z|)_s=(\lambda/2)\cos\delta$. Thus the minimum over initial angles equals $\lambda L-2\log\|\mathcal T_\lambda\|_{\mathrm{op}}$, where $\mathcal T_\lambda$ is the one-period transfer. This interpretation requires no spectral branch choice.
