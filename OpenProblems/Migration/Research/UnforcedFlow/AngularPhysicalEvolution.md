# Reconstructing a free elastic evolution from its angular equation

Let $f(\tau,x)$ be a real $2\pi$-periodic tangent angle and $r(\tau)>0$ its arclength radius. Here $x$ is normalized arclength and $\tau$ is native time. Put $v=f_x$, $w=f_{xx}$, $S=w^2-v^4/2$, and denote spatial average by an overbar. Let $P$ be the mean-zero primitive of $S-\bar S$. The two scalar evolution equations used in the proof are

$$
f_\tau=-f_{xxxx}-\tfrac52 v^2 w + vP,\qquad r_\tau=-r\bar S .
$$

Suppose these equations hold in the interior of a finite native-time interval $[a,b]$, and let the initial period integral of $r e^{if}$ vanish. The regularity hypotheses in `SmoothNative` require four continuous spatial derivatives on each slice, continuity of the scaled tangent on the closed slab, and one joint derivative of that tangent on its interior. The base-point velocity also extends continuously through the two endpoints.

The theorem `AngleRecovery.physical_evolution` constructs closed immersed curves at all physical times $0\le t\le H$, with

$$
H=\int_a^b r(\tau)^4\,d\tau>0.
$$

Each point has physical normal velocity $-(k_{ss}+k^3/2)$ in the interior. The formula in the Lean statement gives the tangential velocity as well. The initial base point can be prescribed anywhere in the plane.

## Conservation and the base point

In complex coordinates put $T=e^{if}$, $A=P-vw$, $B=-(f_{xxx}+v^3/2)$ and $V=(A+iB)T$. Direct differentiation in $x$ gives

$$
V_x=(-\bar S+i f_\tau)T,\qquad (rT)_\tau=rV_x .
$$

The velocity $V$ takes the same value at both ends of each spatial period. Thus $\int_0^{2\pi}rT\,dx$ is conserved, including at both time endpoints. For an arbitrary upper limit $x$, the velocity difference of the primitive is $r(V(x)-V(0))$. Integrating the velocity $rV(0)$ in time fixes the motion of the base point and yields $X_\tau=rV$ at every label. The spatial derivative $X_x=rT$ has norm $r$, so the reconstructed curve is immersed. Changing clocks gives the physical velocity and recovers the normal force computed from the reconstructed curve itself.

This construction takes a sufficiently regular solution of the scalar equations as input. Existence with this regularity on the full proposed migration interval and the validated endpoint comparison are further requirements for the crossing theorem.
