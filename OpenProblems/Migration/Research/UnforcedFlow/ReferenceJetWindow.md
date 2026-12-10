# Curvature-gradient control at launch

The explicit closed reference in this project uses 500 Fourier modes, two dyadic corrections, a closure projection, reflection, and an arclength reparametrization. Write $q$ for its original unprojected angular polynomial including both dyadic corrections. Let $f(t,x)$ be the real tangent angle in normalized arclength on any smooth forward geometric realization of the resulting closed curve. The origin of the native time variable is the launch time. For every $0\le x\le 2\pi$, the following estimates hold.

| Spatial observable at launch | Uniform error |
| --- | --- |
| $f(0,x)-(q(x)+\pi)$ | $3\times10^{-29}$ |
| $f_x(0,x)-q'(x)$ | $10^{-26}$ |
| $f_{xx}(0,x)-q''(x)$ | $10^{-23}$ |

The second derivative in this coordinate equals the curvature gradient times the square of the arclength radius. To account for the nonlinear correction, put $z=1-g e^{-ip}$, $K=1/z$, and $m=(r/8)/|z|$, where $r$ is the actual initial arclength radius and $g$ is the negative of the discarded mean. At the material phase $p=q(L(x))+\pi$, the inverse arclength label satisfies $L'=m$. The derivative of the corrected phase with respect to $p$ is $\Re K$, and $m'=m\Im K$. Differentiating at the actual label yields

$$
 f_{xx}=m^2\left[\bigl(\Re K'+\Re K\,\Im K\bigr)q'(L)^2+\Re K\,q''(L)\right].
$$

The integer coefficients of the third differentiated series give $|q'''|\le 70\,000\,000$ everywhere. This controls the change in $q''$ when evaluated at the true label. The tiny factors in the other terms follow from the certified mean bound.

`ExactInitial.realization_initial_window` gives a single $h>0$ for which the same three errors are strictly less than $4\times10^{-29}$, $2\times10^{-26}$, and $2\times10^{-23}$ for every $0\le t\le h$ and every spatial label in the period. The proof obtains joint continuity from the actual metric, curvature, and curvature gradient, then applies compactness in space. `OneSided.Realization.positive_jet_window` also accepts a continuously varying reference for all three observables.

The theorem supplies no numerical lower bound on $h$. Covering the entire prescribed sequence of time intervals and proving terminal half-plane separation for the true geometric flow require additional estimates.
