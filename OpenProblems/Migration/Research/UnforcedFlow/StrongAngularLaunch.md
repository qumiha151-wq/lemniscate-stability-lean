# Local angular evolution from a smooth periodic initial value

For any smooth real $2\pi$-periodic angle $f_0$, the weighted Fourier fixed-point equation has a local real trajectory. Its Fourier reconstruction assumes the prescribed angle at time zero. It has four continuous spatial derivatives on every closed-interval slice, its fourth derivative is jointly continuous in time and space, and its time derivative on the interior equals the reconstructed nonlinear forcing minus its fourth spatial derivative. The Lean entry point is `Field.smooth_real_launch`.

Each frequency of the forcing is a continuous function of time. The path norm takes the time supremum separately at each frequency before summing. For a native time interval $[0,h]$ the fourth-order heat integral satisfies

$$
\sup_{0\le t\le h}\left|n^4\int_0^t e^{(s-t)n^4}F_n(s)\,ds\right|
\le \sup_{0\le s\le h}|F_n(s)|.
$$

This gives a summable fourth spatial derivative at the endpoints as well as in the interior. Smooth initial data supply their fourth Fourier moment by applying the periodic Fourier differentiation identity to the initial angle. The third derivative follows by taking the mean-zero primitive of the fourth; differentiating the absolutely convergent series identifies all four spatial derivatives. Termwise time differentiation is justified by the same summable bound and the modal evolution equation.

The local duration depends on the input. This result gives the angular regularity and time evolution in Fourier form. Relating that real trajectory to the regular scalar data used by the plane-curve reconstruction, and controlling its lifespan over the whole migration calculation, are distinct remaining steps.
