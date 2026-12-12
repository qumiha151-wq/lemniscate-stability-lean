# Suppression of the second sine mode on a returning arc

Let a smooth plane arc of length one have coincident endpoints and real tangent angle $\theta(t)$, $0\le t\le1$, with
$$
             \int_0^1 e^{i\theta(t)}\,dt=0,\qquad
             E=\int_0^1\theta'(t)^2\,dt\le9\pi .
$$
Subtract the mean of $\theta$. Write $m(t)=(\theta(t)+\theta(1-t))/2$, $q(t)=(\theta(t)-\theta(1-t))/2$, and $p=m'$. All norms and inner products below are on $[0,1]$ with Lebesgue measure. Then
$$
              |\langle p,\sqrt2\sin(2\pi t)\rangle|
                            \le 0.19\,\|p\|_2.                          \tag{1}
$$
There is no assumption on the signed curvature, total turn, simplicity or a similarity equation. A version with $0.24$ uses only coarse bounds on the Euler angle.

## A reference with two exact moments

Take the Euler figure-eight angle $\psi$ on one returning arc, scaled to unit length and centered so that $\psi(1-t)=-\psi(t)$. It satisfies
$$
 \psi''=-\lambda\sin\psi,\quad \psi'(0)=\psi'(1)=0,\quad
 \int e^{i\psi}=0,\quad \psi'^2=2\lambda(\cos\psi-c_*),
 \quad E_*=\int\psi'^2=-2\lambda c_*.
$$
Here $c_*=1-2m_*$, where $2E_{\rm ell}(m_*)=K_{\rm ell}(m_*)$ in the parameter convention for the complete elliptic integrals. We use the bounds
$$
 28.1099<E_*<28.11,\qquad \lambda<21.56.                               \tag{2}
$$
A direct [three-term derivation of these bounds](EulerConstants.md) is available. Equivalently the scalar bounds in [the calibration argument](../LowBending/ZeroTurnCalibration.md) give $112.43960<B_8<112.43962$ and $0.826114765<m_*<0.826114767$. Since $E_*=B_8/4$,
$$
             \lambda=\frac{E_*}{2(2m_*-1)}
             <\frac{28.11}{2(2\cdot0.826114765-1)}<21.55 .
$$
The decimal checks below use only $3.14159<\pi<3.14160$ together with these bounds. No trajectory enclosure is involved. The last section gives coarser independent constants.

Put $S=\sin\psi$, $C=\cos\psi$. Integrating the derivatives of $\psi'S$ and $\psi'SC$ gives
$$
   \int C^2=\tfrac13,\qquad \int C^3=-2c_*/15 .
$$
For the first identity use $0=\int[-S^2+2(C-c_*)C]$ since $\int C=0$. For the second use $0=\int[-S^2C+2(C-c_*)(2C^2-1)]$. In particular
$$
       \|S'\|_2^2=7E_*/15,\qquad \|C'\|_2^2=8E_*/15.                    \tag{3}
$$

Let $e_j=\sqrt2\cos(j\pi t)$, $j\ge1$, and write a subscript $j$ for the Fourier coefficient against $e_j$. All functions under projection have zero mean. The function $S$ has only odd modes and $C$ only even ones. By the gaps to modes $3$ and $4$,
$$
 \begin{aligned}
 \|S-S_1 e_1\|_2^2&\le \frac{7E_*/15-2\pi^2/3}{8\pi^2}<0.29^2,
       & |S_1|&>0.763,\\
 \|C-C_2 e_2\|_2^2&\le \frac{8E_*/15-4\pi^2/3}{12\pi^2}<0.1274^2,
       & |C_2|&>0.563 .
 \end{aligned}                                                         \tag{4}
$$
The coefficient bounds follow by subtraction using $\|S\|_2^2=2/3$ and $\|C\|_2^2=1/3$, in particular $1/3-0.1274^2>0.563^2$. In (4) even $E_*\le9\pi$ suffices. Below we round $0.1274$ up to $0.128$ only after obtaining the coefficient bound. All Fourier gap estimates here are the cosine expansion form of the one-dimensional Poincaré inequality. The derivative norm is the sum of the squared coefficients with weights $j^2\pi^2$, by integration by parts and Parseval for the sine basis.

## Angular proximity in the full energy range

Choose the sign of $\psi$ so that $\psi_1$ and $\theta_1$ have the same sign. Set $\eta=\theta-\psi$, $X=\|\eta\|_2^2$, $P=\|\eta'\|_2$. We first give a coarse estimate $X<0.38$ to select the small branch of a quadratic inequality.

For each $v=\theta,\psi$, closure and $\cos u\ge\pi/4-u^2/\pi$ give $\|v\|_2^2\ge\pi^2/4$. The pointwise inequality follows by minimizing $\cos u+u^2/\pi$ on the nonnegative axis. Its derivative is nonpositive through $\pi/2$ by concavity of sine and nonnegative afterwards. Since $\|v'\|_2^2\le9\pi$, it follows that
$$
 \|v-v_1 e_1\|_2^2\le (9/\pi-\pi^2/4)/3<0.365^2 .
$$
For $\psi$ the denominator improves from $3$ to $8$, giving a tail norm below $0.224$. The same bounds give $1.527<|v_1|<1.693$. Therefore $X<(0.166)^2+(0.365+0.224)^2<0.38$.

By the two closure conditions and the second-order Taylor remainder of the complex exponential,
$$
 \langle \eta,S\rangle^2+\langle\eta,C\rangle^2\le X^2/4.
$$
Also $E-E_*=P^2+2\lambda\langle\eta,S\rangle$ by integration by parts. Hence
$$
                       P^2\le0.165+21.56X .                             \tag{5}
$$
Write $D=\|\eta-\eta_1e_1-\eta_2e_2\|_2^2\le P^2/(9\pi^2)$. By (4), using orthogonality of the odd and even tails,
$$
 \sqrt{\eta_1^2+\eta_2^2}
 \le\max(0.29/0.763,0.128/0.563)\sqrt D + X/(2\cdot0.563)
 \le0.381\sqrt D+0.89X .
$$
Consequently
$$
 X\le1.291D+1.585X^2\le0.0024+0.314X+1.585X^2 .
$$
The convex polynomial $0.0024-0.686X+1.585X^2$ is strictly negative at $0.0036$ and $0.38$, hence on the entire interval between them. It follows that
$$
                   \|\theta-\psi\|_2<0.06,\qquad P<0.493 .             \tag{6}
$$

## The imaginary closure equation

By reflection $\int\sin m\cos q=0$. Write $\sin m\cos q=\frac12 m\int_{-1}^1\cos(q+\tau m)\,d\tau$. Then
$$
 \begin{aligned}
 |\langle m,C\rangle|
 &\le \|m\|_2\left(\tfrac12\int_{-1}^1\|q+\tau m-\psi\|_2^2\,d\tau\right)^{1/2}\\
 &=\|m\|_2(\|q-\psi\|_2^2+\|m\|_2^2/3)^{1/2}
 \le\|m\|_2\sqrt X .
 \end{aligned}
$$
Let $H=\|m-m_2 e_2\|_2$. By (4) and (6),
$$
          (0.563-0.06)|m_2|\le(0.128+0.06)H .
$$
All modes in this tail are even and at least four, so $4\pi H\le\|p\|_2$. Since $\langle p,\sqrt2\sin(2\pi t)\rangle=-2\pi m_2$, we get (1) from $0.188/(2\cdot0.503)<0.19$.

## Coarser scalar information suffices for a factor below one quarter

The same argument only needs $28<E_*\le9\pi$ and $\lambda<24$ to get a factor $0.24$. The upper bound for $E_*$ follows from the scalar calibration applied to the Bernoulli lemniscate. The lower bound follows from the degree-nine tangent inequality for the same scalar calibration. For the estimate on $\lambda$ it suffices that $m_*>4/5$. Indeed the positive coefficients $a_j=\binom{2j}{j}^2(2j+1)/(16^j(2j-1))$ decrease for $j\ge1$, and
$$
 \frac2\pi(2E_{\rm ell}(4/5)-K_{\rm ell}(4/5))
 \ge 1-\sum_{j=1}^5 a_j(4/5)^j-4a_5(4/5)^5>0.
$$
Thus $-c_*>3/5$ and $\lambda=E_*/(-2c_*)<24$. With $P^2\le0.275+24X$ in (5), the quadratic estimate becomes $X\le0.0041+0.354X+1.62X^2$. Testing the endpoints $0.0081$ and $0.38$ gives $\sqrt X<0.09$. In the final projection bound, $0.218/(2\cdot0.473)<0.24$.
