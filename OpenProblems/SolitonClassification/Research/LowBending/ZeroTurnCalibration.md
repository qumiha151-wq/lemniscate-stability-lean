# Sharp bending-energy bound for turning number zero

Let a closed regular \(C^2\) plane curve have length \(L\), signed curvature \(k\) and turning number zero. Write \(U=L\int k^2\,ds\). The exact minimum of \(U\) in this class equals the bending energy of Euler’s figure-eight elastica. This agrees with the constant in Miura’s Li–Yau inequality. [Miura, 2023, Section 2](https://doi.org/10.1007/s00526-023-02559-7)

## The geometric estimate

Let \(\theta\) be a real lift of the tangent angle, parametrized by arclength. Then \(\theta'=k\) and \(\theta(L)=\theta(0)\). Subtract the midpoint of its maximum and minimum, so its range is \([-a,a]\). In these rotated coordinates closure gives \(\int\cos\theta\,ds=\int\sin\theta\,ds=0\). If \(a\le\pi/2\), the cosine is nonnegative everywhere and positive somewhere since zero belongs to the angle range. This proves \(a>\pi/2\).

For continuous \(w\ge0\), take a primitive \(H'=w\). Each of the two arcs between a minimum and a maximum contributes at least \(\int_{-a}^a w(u)\,du\) to the total variation of \(H(\theta)\). Thus
\[
  2\int_{-a}^a w(u)\,du\le\int_0^L w(\theta)|k|\,ds .
\]
If \(a\ge\pi\), the choice \(w=1\) and Cauchy–Schwarz give \(U\ge16a^2\ge16\pi^2\).
For \(\pi/2<a<\pi\), put \(w(u)=\sqrt{\cos u-\cos a}\) on the range of \(\theta\), and \(I(a)=\int_0^a w(u)\,du\). Closure gives \(\int w(\theta)^2\,ds=-L\cos a\). Therefore
\[
                   16 I(a)^2\le (-\cos a) U.                 \tag{1}
\]

## Exact minimum of the scalar bound

Set \(m=\sin^2(a/2)\in(1/2,1)\). Use the parameter convention \(K(m)=\int_0^{\pi/2}(1-m\sin^2\phi)^{-1/2}\,d\phi\) and \(E(m)=\int_0^{\pi/2}\sqrt{1-m\sin^2\phi}\,d\phi\). Write \(D=E-(1-m)K\). Substituting \(\sin(u/2)=\sqrt m\sin\phi\) gives
\[
 I(a)=2\sqrt2\,m\int_0^{\pi/2}\frac{\cos^2\phi}{\sqrt{1-m\sin^2\phi}}\,d\phi
      =2\sqrt2 D(m).
\]
Equation (1) now reads \(U\ge F(m)=128D(m)^2/(2m-1)\).

Differentiation under the integral is justified locally by a uniform positive lower bound for the radicand. The integrand of \(2D'-K\) is the derivative in \(\phi\) of \(\sin\phi\cos\phi/\sqrt{1-m\sin^2\phi}\). This function vanishes at both endpoints, giving \(D'=K/2\). Hence
\[
 \frac{d}{dm}\frac{D(m)}{\sqrt{2m-1}}
       =\frac{K(m)/2-E(m)}{(2m-1)^{3/2}}.
\]
The function \(K-2E\) is strictly increasing by the pointwise monotonicity of the integrands. At \(m=1/2\), the integrand of \(2E-K\) is \(\cos^2\phi/\sqrt{1-\sin^2\phi/2}\), positive in the interior. As \(m\uparrow1\), \(K(m)\to\infty\) by monotone convergence and \(E(m)\to1\) by dominated convergence. Thus \(2E(m_*)=K(m_*)\) has exactly one root \(m_*\in(1/2,1)\), where \(F\) achieves its minimum
\[
 B_8=32(2m_*-1)K(m_*)^2=128(2m_*-1)E(m_*)^2=4\varpi^* .
\]
The integrand of \(D\) is bounded above by \(\cos\phi\) and tends to \(\cos\phi\). Thus \(D\to1\) as \(m\uparrow1\). Since \(F\) is strictly increasing on \((m_*,1)\), \(B_8<128<16\pi^2\), which covers the large-amplitude branch.

## Attainment among closed immersed curves

Take \(a=2\arcsin\sqrt{m_*}\). Solve \(\theta''=-\sin\theta/2\) from \(\theta(0)=a,\ \theta'(0)=0\). Energy conservation gives \(\theta'^2=\cos\theta-\cos a\). The simple endpoint zeros yield finite travel time, and reflection and uniqueness give a periodic oscillation between \(a\) and \(-a\) with four monotone quarter-periods. Its sine has zero time integral by symmetry. The cosine integral on a quarter-period is
\[
 \int_0^a\frac{\cos u}{\sqrt{\cos u-\cos a}}\,du
       =\sqrt2\,\bigl(2E(m_*)-K(m_*)\bigr)=0 .
\]
Integrating the unit tangent gives a smooth closed curve of turning number zero. The four monotone quarters give equality in the variation estimate, while \(|k|=w(\theta)\) gives equality in Cauchy–Schwarz. It therefore attains \(B_8\). Its curvature is that of Euler’s figure-eight elastica, up to scaling, by the pendulum parametrization in the cited article. Attainment here is for the class of all closed zero-turn immersions. The additional similarity equation for free elastic flow requires a separate analysis.

## Strictness for free-elastic similarity profiles

A smooth zero-turn similarity profile cannot attain \(B_8\). Indeed, equality makes it a minimizer of \(U\) among closed zero-turn immersions. Every sufficiently small smooth normal variation \(\gamma_\varepsilon=\gamma+\varepsilon f\nu\) through closed curves stays immersed and keeps its turning number, since its unit tangent varies by homotopy. If \(B=\int k^2\,ds\), the first variation is
\[
  \delta U[f]=\int \big[L(2k_{ss}+k^3)-Bk\big] f\,ds .
\]
For the convention \(T_s=k\nu\), the identities \(\delta ds=-kf\,ds\) and \(\delta k=f_{ss}+k^2f\), followed by two integrations by parts, give the formula. Arbitrary smooth periodic \(f\) then implies \(k_{ss}+k^3/2=\lambda k\), where \(\lambda=B/(2L)>0\).

Let \(X=v+\alpha\gamma+\beta J\gamma\) be the infinitesimal similarity generator, with \(J\) rotation by \(\pi/2\). Its normal projection satisfies \(\langle X,\nu\rangle=-\lambda k\). Since \(X_s=\alpha T+\beta\nu\) and \(\nu_s=-kT\),
\[
  \lambda k'=k\langle X,T\rangle-\beta .
\]
Choose the arclength origin at a zero of \(k\), which exists by zero mean. The integrating factor \(p(s)=\exp[-\lambda^{-1}\int_0^s\langle X,T\rangle\,dr]\) is positive. Integrating \((pk)'=-\beta p/\lambda\) over one full period, with both endpoint values of \(k\) zero, gives \(\beta=0\). Then \(pk\) is identically zero, which would make the closed regular curve a straight line. It follows that every smooth zero-turn similarity profile satisfies \(U>B_8\). This strict exclusion at the endpoint follows from the similarity equation and needs no classification of equality curves.

## Finite certificate that the bound exceeds 112

Put \(b_j=\binom{2j}{j}/4^j\). The polynomial \(Q_N(z)=\sum_{j=0}^N b_jz^j\) satisfies
\[
   2(1-z)Q_N'(z)-Q_N(z)=-(2N+1)b_Nz^N.
\]
Differentiating \(Q_N(z)\sqrt{1-z}\) gives \(Q_N(z)\le(1-z)^{-1/2}\) on \(0\le z<1\). Integration by parts for the Wallis integrals gives \(\int_0^{\pi/2}\sin^{2j}\phi\cos^2\phi\,d\phi=\pi b_j/[4(j+1)]\). Applying the polynomial bound in \(D(m)\) now gives
\[
 D(m)\ge \frac{\pi}{4} f_N(m),\qquad
 f_N(m)=\sum_{j=0}^N \frac{b_j^2}{j+1}m^{j+1}.
\]
This polynomial is convex on the positive half-line. Let \(r=5/6\), \(v=f_N'(r)\), and \(u=f_N(r)-rv\). Its tangent \(u+vm\) is positive on \(m>1/2\) provided \(v/2+u>0\). The identity
\[
 (u+vm)^2-v(v+2u)(2m-1)=(vm-u-v)^2
\]
gives \(F(m)\ge8\pi^2 v(v+2u)\). At \(N=9\), exact rational arithmetic verifies \(v/2+u>0\) and \(8(157/50)^2v(v+2u)>112.0365\). At \(N=5\), the analogous bound exceeds \(110.9160\).

The accompanying computation also encloses the exact sharp value in \(112.43960<B_8<112.43962\). For that calculation, expand the integrands and use the Wallis moments to get \(2K/\pi=1+\sum_{j\ge1}b_j^2m^j\) and \(2(2E-K)/\pi=1-\sum_{j\ge1}b_j^2m^j(2j+1)/(2j-1)\). The positive coefficients in both sums decrease, giving geometric tail bounds after 120 terms at each endpoint. The signs enclose the root between \(0.826114765\) and \(0.826114767\). Monotonicity of \((2m-1)K(m)^2\) on \((1/2,1)\) gives the stated energy interval. [Exact rational computation](certificate.py)
