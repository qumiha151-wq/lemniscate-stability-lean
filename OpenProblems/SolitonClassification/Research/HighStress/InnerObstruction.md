# A nonzero first harmonic in the complex inner equation

This is a local result about a singular scaling of the complexified profile equation. In this scaling a possible exact integration by a convergent Laurent change of phase can be ruled out. We prove factorial growth with nonzero limiting coefficients at both first Fourier frequencies. The proof uses a [finite integer calculation](verify_inner_modes.py) for one periodic scalar equation. All infinite tails are estimated below.

The two Fourier coefficients here concern the **inner formal phase**, not the auxiliary closure function of [MirrorDefect.md](MirrorDefect.md). Identifying the latter with inner data would require a matching argument across the complex singularity. No such identification is assumed or proved here.

## 1. Singular scaling and a scalar equation

Use (3) of [MirrorDefect.md](MirrorDefect.md), continuing the complex conjugates of $Y,\Pi$ as independent variables $Y^-,\Pi^-$. At the upper critical point of [ComplexStrip.md](ComplexStrip.md),
$$
     \xi_*=\pi/2+i\operatorname{atanh}t,\qquad
             \Pi=0,\quad \Pi^-\ne0,\quad Y\ne0
$$
in the averaged motion. Indeed $\cos\xi_*=-it/\sqrt{1-t^2}$ and $\sin\xi_*=1/\sqrt{1-t^2}$. In particular $\Pi$ has a simple zero in $\xi$ and $w=\Pi\Pi^-$ vanishes to order one there. A displacement of order $\sqrt\varepsilon$ in $\xi$ corresponds to order $\varepsilon$ in the averaged phase clock.

Write $\ell=\sqrt\varepsilon$, $\Pi=\ell p$, $\Pi^-=r$, and rescale the $\sigma$ derivative by multiplying it by $\ell$, denoting the result by a dot. The origin of this local independent variable is immaterial. Put
$$
 h=v-iu,\qquad g=u+iv,\qquad G=Uh/2,\qquad f=(3v/2+iu)h.
$$
Here $u=U^2/2,\ v=U'$, with prime denoting the $\phi$ derivative of the unit oscillator. In the limit $\ell\to0,\ d\to1$ the positions $Y,Y^-$ are constant. Denote $-Y/2$ by $C\ne0$. Then
$$
   \dot p=C(v/2+iu)h,\qquad
   \dot r=\frac{Cr}{p}(v/2-iu)h,\qquad
   \dot\phi=pr-CG/p .                                                 \tag{1}
$$
These are limits of the vector fields locally uniformly on compact subsets with $p,r\ne0$ and finite analytic oscillator data. In fact
$$
    \ell L=\frac{dY}{2p}(v-iu)+\ell\frac{d^-Y^-}{2r}(v+iu),\quad
    \dot Y=\ell^2 p(u-iv),\quad \dot Y^-=\ell r(u+iv)
$$
with $d^-$ the continued conjugate. Substitution proves (1) without a claim that any particular complex trajectory reaches the scaling.

A scalar equation follows for $Z=p^2r/C$ on using $\phi$ as variable. The identities
$$
      g'=-iUg,\quad G=g'/2,\quad G'=-(1+3g^2)/4,\quad
           f=(5-g^2)/4=4/3+G'/3
$$
follow from the oscillator equation and $u^2+v^2=1$. In particular
$$
       \frac{dZ}{d\phi}=\frac{fZ}{Z-G},\qquad
       \frac{d\log r}{d\phi}=\frac{G'}{Z-G}.
$$
The second notation denotes $r'/r$. As a check, if $V$ is a variation of $Z$ in its initial value, then $r(1-G/Z)V$ is constant by these equations, since $V'/V=-fG/(Z-G)^2$. Setting
$$
                   q=\phi+G/4,\qquad z=3Z/4,\qquad H(q)=3G(\phi)/4
$$
and inverting the direction of differentiation gives the scalar equation
$$
                         \frac{dq}{dz}=1-\frac{H(q)}{z}.              \tag{2}
$$
Here $q'=3f/4$ as a function of $\phi$. These identities hold where the indicated variables are valid. We use (2) for large $z$ and $q$ near the real circle of period $P$.

## 2. A real contour for $q$

The function $q(\phi)$ is complex-valued even for real $\phi$. We justify the periodic inverse used for real $q$ and give quantitative bounds. Since
$$
                  (g')^2=-g(1+g^2),\qquad |g(x)|=1
                             \quad(x\text{ real}),
$$
along a vertical segment at height $s$ in either direction the magnitude $r_g=|g|$ satisfies
$$
           \frac{d r_g}{ds}\le\sqrt{r_g+r_g^3}
                         \le \frac{(1+r_g)^2}{2\sqrt2}.
$$
The last inequality follows by expanding $(1+r_g)^4-8(r_g+r_g^3)=(1-r_g)^4$. The estimate works also with upper one-sided derivatives. Integration gives $r_g\le(\sqrt2+s)/(\sqrt2-s)<5/3$ for $0\le s\le1/3$. Both $g$ and $g'$ stay bounded, so the polynomial equation $g''=-(1+3g^2)/2$ extends the solution throughout a neighbourhood of this closed strip. The extensions agree by uniqueness and periodicity. It follows there on the closed strip that
$$
             |G|\le\tfrac12\sqrt{170/27}<4/3,\qquad
                 \operatorname{Re} q'=\operatorname{Re}\frac{3(5-g^2)}{16}>0.
$$
Indeed $r_g+r_g^3\le 170/27$. The straight-line derivative test gives injectivity. For each real $q$, replacing $G/4$ by $tG/4$ for $0\le t\le1$ continues the inverse from the identity. The displacement bound prevents reaching the strip boundary and the derivative never vanishes. The same bound gives an inverse near the whole real circle. Consequently $H$ is analytic periodic there and $\|H\|_\infty<1$ on the real axis.

Write $\kappa=2\pi/P$. The mean of $H$ in the real $q$ variable is zero. One may integrate along the image of real $\phi$ since both the real $q$ line and this image lie in the same simply connected image of the $\phi$ strip. The integrand $H\,dq$ becomes $(3/4)G(1+G'/4)d\phi$, of mean zero since $G=g'/2$. This change of contour is valid for every holomorphic periodic integrand on the image strip. The sides of any period segment joining the two contours cancel by periodicity. We use $0<\kappa<1$, also verified in Section 5.

## 3. The formal phase and its divergent harmonics

Seek a first integral of (2) of the form
$$
               I(q,z)=q-z+\sum_{n\ge1} h_n(q)z^{-n}
$$
with periodic coefficients. Differentiation along (2) gives
$$
          h_1'=H,\qquad h_{n+1}'=n h_n+H h_n'                         \tag{3}
$$
where here primes denote $q$ derivatives. In each equation the constant of $h_n$ is determined uniquely by requiring zero mean of the next derivative. This gives a unique formal series. Each coefficient extends analytically to the image of the $\phi$ strip, by taking a primitive there and using the vanishing period integral.

Use the orthonormal Fourier functions $\exp(ij\kappa q)$, with $L^2$ norm for the probability measure $dq/P$. On their zero-mean subspace let $\mathsf D$ be the Fourier multiplier $-i/j$ and $\mathsf K$ multiplication by $\kappa H$ followed by projection to zero mean. Define
$$
      V_n=\frac{\kappa^{n-1}}{(n-1)!}h_n',\qquad
                V_1=H,\qquad V_{n+1}=(\mathsf D+\mathsf K/n)V_n.       \tag{4}
$$
The recurrence follows immediately from (3). We have $\|\mathsf K\|<1$.

**Theorem.** For each $j=\pm1$, the limit
$$
         \lim_{n\to\infty}(-i/j)^{1-n}\widehat V_n(j)
$$
exists and has magnitude greater than $3/50$. In particular (2) has no first integral of the displayed form holomorphic in $1/z$ near zero after subtraction of $q-z$, with periodic holomorphic coefficients on a common neighbourhood of the real $q$ circle.

The finite estimates used to prove this are
$$
                \|V_{61}\|_2<3/5,\qquad
         3/20<|\widehat V_{61}(\pm1)|<4/25.                          \tag{5}
$$
Their proof is in Sections 5–6. The nonexistence conclusion follows from factorial growth at either first frequency, which is incompatible with Cauchy estimates. Equivalently, for the Borel series
$$
         \sum_{n\ge1}\widehat{h_n'}(j)\frac{\zeta^{n-1}}{(n-1)!}
$$
the radius is $\kappa$ for $j=\pm1$. Along $\zeta=ij\kappa t$ multiplying the series by $1-t$ gives a nonzero limit as $t\uparrow1$ by Abel averaging of a converging sequence. This is a radial singularity statement and does not assume a meromorphic continuation.

## 4. Estimating the full infinite tail

Let $\mathsf P$ be the orthogonal projection to $j=\pm1$ and $\mathsf Q$ its complement in the zero-mean space. Set $a_n=\|\mathsf P V_n\|_2$ and $b_n=\|\mathsf Q V_n\|_2$. Write $\mathsf D_1$ for the restriction to the first pair of frequencies. Then $\mathsf D_1^2=-1$, $\|\mathsf D\mathsf Q\|\le1/2$, and
$$
   \mathsf P(\mathsf D\mathsf K+\mathsf K\mathsf D)\mathsf P=0.
$$
Indeed the diagonal of the first block of $\mathsf K$ vanishes because $H$ has zero mean and the two diagonal entries of $\mathsf D_1$ are opposite. Equation (4) implies, for $n\ge61$,
$$
 \begin{aligned}
   b_{n+1}&\le .52 b_n+a_n/n,\\
   \|\mathsf P V_{n+2}+\mathsf P V_n\|_2&\le 2a_n/n^2+2b_n/n .          \tag{6}
 \end{aligned}
$$
For the second estimate expand the two factors of (4). The terms linear in $\mathsf K$ on the first block cost at most $a_n/(n(n+1))$ by the cancellation. On the remaining block they cost $(1/n+1/(2(n+1))) b_n$. The quadratic term costs at most $(a_n+b_n)/(n(n+1))$.

Put $N=61$. On any finite range starting at $N$ on which $a_n\le .35$, the first estimate gives
$$
 \sum b_n/n\ \le\frac{.6/N+.35/(N-1)}{1-.52},
$$
where the sum is over that range. This follows by shifting the index by one, enlarging denominators in the forward shift and using $\sum_{n\ge N}n^{-2}\le1/(N-1)$. Hence the sum of the pair errors in (6) is less than $.078$. The error in the single step at $N$ is at most $.6/N$. By (5), $a_N<.23$. Pairing from $N$ or $N+1$ gives
$$
                    a_n<.23+.6/61+.078<.35
$$
and proves the assumed bound by induction for all $n$. The same estimates now give convergence of $\mathsf D_1^{1-n}\mathsf P V_n$ separately in the even and odd subsequences. Their difference tends to zero because the one-step error is bounded by $(a_n+b_n)/n$ and $b_n$ stays bounded by (6). The magnitude of each limiting coefficient is at least $.15-.6/61-.078>.06$ as claimed.

## 5. Certifying the unit oscillator

We specify the complete error estimates for [verify_inner_modes.py](verify_inner_modes.py). Run it with Python 3 and assertions enabled. No packages or input files are needed. Write $\theta=\kappa\phi$ and use the norm
$$
             \|a\|_*=\sum_{j\in\mathbb Z}|a_j|R^{|j|},
                         \qquad R=3/2
$$
on Fourier series in $\theta$. It is submultiplicative by the triangle inequality for the indices. First restrict to real even coefficient sequences supported on odd frequencies. Set $a_1=a_{-1}=1$, $a=A+y$ with $A=e^{i\theta}+e^{-i\theta}$ and $y$ the higher modes. Define
$$
       B=[a^3]_1,\qquad N(a)_j=
       \begin{cases}
             [a^3]_j/j^2& |j|\ge3,\\
             0&\text{otherwise}.
       \end{cases}
$$
Here $[\,\cdot\,]_j$ takes a Fourier coefficient. Solve $y=N(a)/B$ by contraction. A solution gives
$$
             U=\frac{\sqrt2\,a}{a(0)},\qquad \kappa=\frac{\sqrt B}{a(0)}.
$$
In fact $-a_{\theta\theta}=a^3/B$ in every mode. Hence $U''=-U^3/2$ in $\phi$, $U(0)=\sqrt2$, and $U'(0)=0$. Since $a_1=1$, the fundamental period in $\theta$ is $2\pi$. The checks below give positive $a(0)$ and $0<\kappa<1$.

The arbitrary finite starting approximation $a^0$ is generated in the first loop of the routine named `oscillator`. Its method of preparation is not used in the proof. The independent checks on it give, writing $y^0=a^0-A$,
$$
       \|y^0\|_*\le .339,\qquad B^0\ge3.14,\qquad
       \|N(a^0)\|_*\le1.07,\qquad
       \|N(a^0)/B^0-y^0\|_*\le r_0<10^{-80}.
$$
The variable named `residual` divided by the grid size is $r_0$. To justify the ball of radius $10 r_0$ in the higher modes, it is enough to work in the ball of radius $.001$ around $y^0$. There $\|y\|_*\le .34$, and $\|a^2-A^2\|_*\le L=6\cdot .34+.34^2$. The operator multiplying a higher-mode perturbation by $A^2$ and then applying the high-frequency multiplier $1/j^2$ has norm at most
$$
                  2/9+R^2/25 .
$$
Indeed in a column $|j|=3$ the shift toward the origin is discarded. For $|j|\ge5$ the column bound is at most $R^{-2}/9+2/25+R^2/49$, which is smaller. Also the first coefficient of $A^2$ times such a perturbation is just its third coefficient. Evenness bounds that coefficient by the norm divided by $2R^3$, and bounds any first coefficient by the norm divided by $2R$. Consequently
$$
           \|DN\|\le3(2/9+R^2/25+L/9)<1.66,\qquad
           \|DB\|\le3(1/(2R^3)+L/(2R))<2.61.
$$
Thus $B>3.1$, $\|N\|_*<1.08$ throughout the ball. The derivative bound for $N/B$ is at most $1.66/3.1+1.08\cdot2.61/3.1^2<.9$. This proves contraction and invariance on the closed ball of radius $10r_0$, including the trivial case of zero residual. The function `widen` in the oscillator routine uses this radius.

## 6. Computing (5) with weighted errors

Only real Fourier coefficients need be stored. To reconstruct $g$ without any unbounded differentiation in the weighted norm, use the multiplier $J_0$ equal to $1/j$ for $j\ne0$ and zero at $j=0$. Then
$$
             g=U^2/2-J_0(U^3)/(2\kappa),\quad
             G=-iG_0,\quad G_0=Ug/2,\quad
             H(q(\phi))=-iH_0,\quad H_0=3G_0/4,\quad
             P_0=q'(\phi)=1-(1+3g^2)/16 .
$$
The first equation follows from the oscillator by taking Fourier coefficients. In the code the names `G`, `H`, `P` denote the three quantities $G_0,H_0,P_0$.

Define $V_n(q(\phi))=(-i)^n W_n(\theta)$. A primitive in $q$, multiplied by $\kappa$, can be computed in $\theta$ by multiplying the derivative data by $P_0$ and using the multiplier $-iJ_0$. The constant is fixed by zero $q$ mean. The contour rule in Section 2 hence gives (4) as
$$
       W_1=H_0,\qquad
       D_n=J_0(P_0 W_n)+\kappa H_0 W_n/n,\qquad
       W_{n+1}=D_n-[P_0 D_n]_0 .
$$
All identities here first hold on the real $\phi$ contour and extend wherever both sides are holomorphic. For real $q$ the inverse has $|\operatorname{Im}\phi|<1/3$. Since $\kappa<1$ and $e^{1/3}<3/2$, the norm $\|W_n\|_*$ bounds the supremum of $V_n$ for real $q$. The two Fourier coefficients are
$$
               \widehat V_n(j)=(-i)^n
                 [P_0 W_n \exp(-j\kappa G_0/4)]_j,\qquad j=\pm1,
$$
by the same change of contour. These are precisely the final tests in `verify`. In the exponential calculation the argument norm is checked to be at most one, so truncation after degree 20 costs at most $3/21!$.

For clarity, `Ball` stores integers for the center coefficients on $|j|\le192$ and a single nonnegative integer error in the weighted norm, all divided by $Q=2^{600}$. The function `wnorm` rounds upward in Horner evaluation of the weighted norm. Addition adds the errors. In multiplying two centers, the full integer convolution is formed. The coefficients retained after rounding down are subtracted back from this convolution at its original scale, leaving the exact rounding and truncation residual, measured by `wnorm`. In real units, for centers $a,b$ with errors $r,s$ the remaining product error is bounded by $\|a\|_*s+r(\|b\|_*+s)$. The conversion of the total error back to the grid rounds upward. Integer division uses the exact residual on the retained modes. The two Fourier multipliers cost operator norms at most $1$ and $1/9$ respectively, with a grid unit per retained mode added in weighted norm. Taking any coefficient or evaluating at zero angle costs at most the input error. For positive scalar square root and inversion, both endpoint images are rounded down and one grid unit is added to their range. These rules account for all truncations in the validation, including the product used to test the arbitrary initial approximation.

The finite checks and (6) therefore prove factorial divergence without an assumption about the singularities of the global closed profiles.


## 7. A decreasing bound for all the remaining orders

There is an alternative to summing the two inequalities in (6). Put
$$
        R_n=\frac{4.2 b_n}{n}+\frac{2.17}{n-1},\qquad n\ge61 .
$$
When $a_n\le.35$, (6) gives
$$
        R_{n+1}+2a_n/n^2+2b_n/n\le R_n .
$$
Indeed replacing $n+1$ by $n$ in the first denominator costs no more than $4.2(.52b_n+.35/n)/n$. The coefficient $4.2(1-.52)$ exceeds $2$, and $2.17=(4.2+2)\cdot .35$. This pays for both terms in the error.

For $z_n=(-i/j)^{1-n}\widehat V_n(j)$, (5) gives $a_{61}<.23$, $b_{61}<.6$, $|z_{61}|>.15$ and $R_{61}\le.078$. The change of the pair after removal of the diagonal phase in one step is at most $.6/61<.01$. Thus $a_{62}<.24$ and $|z_{62}|>.14$. By induction both $a_n,a_{n+1}$ are at most $.35-R_n$ and both $|z_n|,|z_{n+1}|$ are at least $.061+R_n$. Also $b_n\le1$. For $k\ge n$, pairing steps and allowing one initial unpaired step gives
$$
             |z_k-z_n|\le 2/n+R_n.
$$
This proves convergence and the desired strict lower bound in any complete normed space with these scalar estimates. See the [formal limit theorem](../../SolitonClassification/InnerLimit.lean).
