# Quantitative proximity on a full zero-turn period

Let a smooth closed immersed plane curve have turning number zero and normalized bending $U=L\int\kappa^2\,ds\le36\pi$. Use $t=2s/L$ and normalized integration $\langle f\rangle=\tfrac12\int_0^2 f(t)\,dt$, including in all norms and inner products. A continuous real tangent angle $\theta$ is periodic. Rotate the curve to give this angle mean zero and translate its parameter to make the first harmonic a positive multiple of $\cos(\pi t)$. Then
$$
 \|\theta-\psi\|_2^2<0.005,\qquad
 \|\theta'-\psi'\|_2<0.51,\qquad
 \|\theta-\psi\|_\infty<0.222 .
$$
Here $\psi$ is the Euler figure-eight angle of the [returning arc lemma](ReturningAngleModes.md), chosen with positive first cosine coefficient and extended evenly and periodically to period two. The proof requires neither a symmetry of the given curve nor a similarity equation. It does not use the locations of crossing visits or curvature zeros.

## Selecting a phase

Use the orthonormal modes $\sqrt2\cos(j\pi t)$ and $\sqrt2\sin(j\pi t)$, $j\ge1$. We have $\langle e^{i\theta}\rangle=0$ and $E=\|\theta'\|_2^2=U/4\le9\pi$. The same closure and bound hold for $\psi$, with $E_*=\|\psi'\|_2^2$. As in the [returning arc lemma](ReturningAngleModes.md), closure and $\cos x\ge\pi/4-x^2/\pi$ imply $\|v\|_2^2\ge\pi^2/4$ for either angle. Thus the squared norm beyond the first harmonic is at most
$$
 (9/\pi-\pi^2/4)/3<0.365^2
$$
by the spectral gap. For $\psi$ the denominator is $8$, giving a tail norm below $0.224$. The first harmonic has norm strictly between $1.527$ and $1.693$ in either case, so the phase choice is possible. Write
$$
 \eta=\theta-\psi,\quad X=\|\eta\|_2^2,\quad P=\|\eta'\|_2.
$$
Alignment gives $X<0.166^2+(0.365+0.224)^2<0.38$.

For $S=\sin\psi$ and $C=\cos\psi$, the even extension preserves the moments and cosine coefficients in the returning arc lemma. Thus $S$ has only odd cosine frequencies and $C$ only even cosine frequencies, both with zero mean. With $e_j=\sqrt2\cos(j\pi t)$ and subscripts for coefficients,
$$
 |S_1|>0.763,\quad \|S-S_1 e_1\|_2<0.29,\quad
 \|C\|_2^2=1/3,\quad \|C-C_2e_2\|_2<0.128 .
$$
We also have $\psi''=-\lambda S$ with $0<\lambda<21.56$, and $E-E_*<0.165$.

## A first estimate

Put $h=\langle\eta,e_1\rangle$. Denote by $A,B,T$ the norms of the projections of $\eta$ onto frequency $2$, the odd frequencies $j\ge3$, and the even frequencies $j\ge4$, respectively. Each of these projections includes both sines and cosines. In particular no smallness is assumed for the sine at frequency $2$. Then
$$
 X=h^2+A^2+B^2+T^2,\qquad P^2\ge\pi^2(h^2+4A^2+9B^2+16T^2).
$$
Subtract the two cosine closure identities and use the second-order remainder to get $|\langle S,\eta\rangle|\le X/2$. It follows that
$$
 |h|\le0.381 B+0.656 X,\qquad
 P^2=E-E_*-2\lambda\langle S,\eta\rangle\le0.165+21.56 X .       \tag{1}
$$
The frequency bound gives $P^2\ge\pi^2(4X-3h^2+5B^2)$. Completing a square,
$$
 3h^2-5B^2\le\frac{15(0.656)^2}{5-3(0.381)^2}X^2,
 \qquad P^2\ge4\pi^2 X-13.97X^2.
$$
Together with (1) this gives $X<0.0093$, since $0.165-(4\pi^2-21.56)X+13.97X^2$ is negative at both $0.0093$ and $0.38$. In particular $P<0.605$ and $39.34 X\le P^2$. By (1),
$$
 |h|\le \left(\frac{0.381}{3\pi}+0.656\sqrt{\frac{0.0093}{39.34}}\right)P
 <0.051P
$$
when $P>0$. The case $P=0$ is immediate. Applying Cauchy–Schwarz to all higher Fourier modes gives
$$
 \|\eta\|_\infty\le\sqrt2|h|+
 \left(\sum_{j\ge2}\frac{2}{j^2\pi^2}\right)^{1/2}P
 \le(\sqrt2\cdot0.051+0.362)P\le0.435 P .                             \tag{2}
$$

## Using the quadratic term in closure

The next Taylor term gives
$$
 P^2\le 0.165+\lambda\langle C\eta^2\rangle
             +\frac{\lambda}{3}\|\eta\|_\infty X
 \le0.165+\lambda\langle C\eta^2\rangle+1.90 X .                 \tag{3}
$$
Multiplication by $C$ preserves frequency parity. The odd contribution to $\langle C\eta^2\rangle$ is at most $h^2+B^2$. For the even contribution let $a$ and $w$ be the projections of norms $A$ and $T$. Since $a^2-A^2$ is at frequency $4$ with norm $A^2/\sqrt2$,
$$
 |\langle C a^2\rangle|\le0.128 A^2/\sqrt2<0.091 A^2
$$
if $A>0$, and it is zero otherwise. The projection of $e_2 a$ to the frequencies $j\ge4$ has norm $A/\sqrt2$, while $\|a\|_\infty\le\sqrt2 A$. Consequently
$$
 |\langle C a w\rangle|\le
 (1/\sqrt6+\sqrt2\cdot0.128)AT\le0.6 AT.
$$
Combining these bounds with $C\le1$ gives
$$
 \lambda\langle C\eta^2\rangle\le
 21.56\left(h^2+B^2+0.091A^2+1.2AT+T^2\right).                  \tag{4}
$$

For the derivative estimate use
$$
 21.56(0.091A^2+1.2AT+T^2)
       \le0.263\pi^2(4A^2+16T^2).
$$
Indeed $(0.263\cdot4\pi^2-21.56\cdot0.091)(0.263\cdot16\pi^2-21.56)>(21.56\cdot0.6)^2$, with positive factors. Also $21.56<0.263\cdot9\pi^2$, so (3) and (4) imply
$$
 P^2\le0.165+\left(0.263+(21.56-0.263\pi^2)(0.051)^2+
                    1.90/39.34\right)P^2
       \le0.165+0.361P^2.
$$
Hence $P<0.51$ and (2) gives the asserted uniform estimate.

For the angle estimate use the excess above frequency $2$. From (3) and (4),
$$
 (4\pi^2-1.90)X\le 0.165+
   (3\pi^2+21.56)h^2-(5\pi^2-21.56)B^2
   +21.56(0.091 A^2+1.2AT)-(12\pi^2-21.56)T^2 .
$$
The terms in $h,B$ are at most
$$
 51.2(0.381B+0.656X)^2-27.78 B^2\le31X^2
$$
by completing the square in $B$. Completing the square in $T$ bounds the terms in $A,T$ by
$$
 \left(21.56\cdot0.091+
             \frac{(21.56\cdot0.6)^2}{12\pi^2-21.56}\right)A^2
 \le3.7X.
$$
Using $X<0.0093$ gives $(4\pi^2-1.90-3.7-31\cdot0.0093)X\le0.165$, which proves $X<0.005$. The scalar roundings above require only $3.14159<\pi<3.14160$.
