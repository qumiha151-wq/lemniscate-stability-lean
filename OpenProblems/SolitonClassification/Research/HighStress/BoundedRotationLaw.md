# A necessary angle law for every bounded support rotation at high stress

The angle function in [AngleSplitting.md](AngleSplitting.md) also governs profiles with no assumed symmetry, including mixed rotating and dilating profiles. Use the notation of [SelectedEccentricity.md](SelectedEccentricity.md), with $R=A$, $\varepsilon=A^{-2}$. In the formulas below let
$$
 F(t)=\frac{3\pi}{32\gamma}(1+z)\mathscr Q(cz),
 \qquad z=\frac{(1-t^2)^2}{4t^2},\qquad 0<t\le1 .
$$

**Statement.** Consider a sequence of support periods with $A\to\infty$, $\min w\ge\delta>0$ and $0<\alpha\le C$. Exclude the two short-period families of [ShortPeriodClassification.md](ShortPeriodClassification.md). For every sufficiently late member let $j$ be the number of fast phase periods, equivalently half the number of inflections. Let $n$ be the nearest integer to $\alpha/\pi$. Then $n\ge1$ eventually, $\alpha-n\pi\to0$, and
$$
             \left(\frac jn\right)^2
                    \left(\frac{\alpha}{n\pi}-1\right)
                    -F\big(\sqrt{\min w}\big)\ \longrightarrow\ 0 .      \tag{1}
$$
For negative rotations apply reflection and use $|\alpha|$. In particular the minimum of $F$ is a sharp asymptotic lower bound for the scaled angle difference when no particular $\delta$ is prescribed. It is attained in the limit by the reflected families at the minimizing axis ratio. The circular endpoint $t=1$ is included in the necessity assertion.

**First limits.** The turning and period estimates in [ShortPeriodClassification.md](ShortPeriodClassification.md) bound $\ell/A$ above and away from zero. Pass to any subsequence along which this ratio has a limit and $\min w\to t^2$, and take the limiting oscillator there. On a noncircular ellipse the limiting stress has a least slow period equal to one half revolution. The limiting support time must be an integer multiple of that period. In the circular case the normalized increment argument of the same reference gives a positive integer multiple of $\pi/\omega$, again a number of half revolutions. The rotation of $e$ equals $\alpha$ and passes to the limit by uniform convergence of directions and lifting of the small relative angles. Hence $\alpha\to n\pi$ with a fixed positive integer $n$ on this subsequence, eventually the nearest integer in the statement. Since $\phi$ advances by $jP$ and $w$ is bounded below, (3) of [SelectedEccentricity.md](SelectedEccentricity.md) gives
$$
              jP\varepsilon\ \longrightarrow\
               \int w\,d\sigma=\frac{n\pi(1+t^2)}{2\omega}.              \tag{2}
$$
Here the integral is over $n$ limiting half revolutions, and the maximum length of $\Pi$ is one.

**Angle at second order.** Use the section $\phi=0\bmod P$ and write $Z=(x,y,w)$. Let $C_\varepsilon(Z)$ be the initial corrected quantity $\mathcal C$ of (5) in [SelectedEccentricity.md](SelectedEccentricity.md), taking $\psi=0$ initially. Thus $C_\varepsilon\to\mathcal E=w(c+(x+iy)^2)$ in first derivatives. Define $I_j(Z)$ to be the change of $\mathcal C$ over phase length $jP$, divided by $\varepsilon^2$. Each section point $Z_k$ on the given support satisfies the exact equality
$$
             I_j(Z_k)=\frac{e^{2i\alpha}-1}{\varepsilon^2}
                            C_\varepsilon(Z_k).                         \tag{3}
$$
The other phase variables repeat, and the final direction of $e$ differs by angle $\alpha$. Changing the initial direction to one leaves (3) valid by rotation covariance. Along the actual data the limit of $I_j$ is the integral in (9) of that proof over $n$ half turns. This follows from the same averaging argument, with the mixed term $O(|b|/\varepsilon^2)=o(1)$ by [ExponentialPitch.md](ExponentialPitch.md).

If $t<1$ the limiting $\mathcal E$ is nonzero, so division in (3) gives
$$
          \frac{e^{2i\alpha}-1}{\varepsilon^2}\ \longrightarrow\
           \frac{i n\pi}{2\omega\sqrt c\,t^2}
                         \mathscr Q\!\left(\frac{c(1-t^2)^2}{4t^2}\right).
                                                                         \tag{4}
$$

At $t=1$ take two consecutive section points whose difference has largest norm in the cyclic list. The difference is nonzero outside the short families. Pass to a limit $d$ of the corresponding unit difference vectors. As in Section 5 of [SelectedEccentricity.md](SelectedEccentricity.md), $DE(Z_*)d=0$ at $Z_*=(0,-\sqrt c,1)$. This step uses only the cyclic list and bounded $j\varepsilon$. In particular $D\mathcal E(Z_*)d\ne0$. The function $I_j$ converges in first derivatives near $Z_*$ to the function $I_\infty$ of (11) there by (2). The computation of its derivative along this size-preserving direction gives
$$
        DI_\infty(Z_*)d=\frac{i n\pi}{2\omega\sqrt c}
                                \mathscr Q(0)D\mathcal E(Z_*)d .
$$
Subtract (3) for the two section points and divide by the norm of their difference. The left side converges to this derivative, and the divided difference of $C_\varepsilon$ converges to $D\mathcal E(Z_*)d\ne0$. This proves (4) also for the circular limit, without dividing by the vanishing eccentricity.

Finally $\alpha-n\pi\to0$, so (4) determines $(\alpha-n\pi)/\varepsilon^2$ by division by $2i$. Combining with (2) gives (1) on this subsequence. The same argument applies after extraction from every subsequence and proves the stated limit.
