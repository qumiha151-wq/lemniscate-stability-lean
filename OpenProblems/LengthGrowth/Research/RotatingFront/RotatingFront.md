# A rotating elastic profile connecting oppositely oriented unit circles

We construct a complete bounded nonclosed similarity profile of the free elastic flow. It has opposite circular limits at its two ends and emits an increasing amount of arclength into the circular parts under the normalized dynamics. We also construct closed immersed curves with arbitrarily large energy–length product and a strictly positive instantaneous normalized drift. The profile itself has infinite length. The closed curves are separate initial data. These results do not decide the long-time length bound on a single closed trajectory.

## 1. Statement

Use the left normal $N=iT$, $T_s=kN$, and write $F=k_{ss}+k^3/2$. There exist real numbers
$$
   -2.377542<p_0<-2.377541,\qquad 0.115035<\omega<0.115036
$$
such that the initial value problem
$$
 \begin{aligned}
 k'&=p,& p'&=F-k^3/2,& F'&=kG+\omega,& G'&=1/2-kF,\\
 (k,p,F,G)(0)&=(0,p_0,0,0)
 \end{aligned}                                                       \tag{1}
$$
has a solution on the whole line with exponential limits
$$
 (k,p,F,G)\ \longrightarrow\
 \begin{cases}
 (1,0,1/2,-\omega) & s\to+\infty,\\
 (-1,0,-1/2,\omega) & s\to-\infty.
 \end{cases}
$$
It suffices to construct the positive half. Reflection extends $k,F,G$ oddly and $p$ evenly, by uniqueness for (1).

The proof uses two small Python files, [front_data.py](front_data.py) and [check_front.py](check_front.py). From their directory run `python -B check_front.py` with Python 3 and assertions enabled. The proof data consist of two integers. The checks use integer arithmetic without numerical packages or external tables. They verify a polynomial residual, a terminal residual and a finite matrix inverse bound. This is a computer-assisted analytic proof.

## 2. Circular tail

Write $y=(k,p,F,G,\omega)$ and $f(y)$ for the right hand side of (1) augmented by $\omega'=0$. Use the maximum norm on vectors and its induced matrix norm. Let $Q=2^{128}$ and set
$$
  \bar p=-809035527403023281106366189113116557190/Q,\qquad
  \bar\omega=39144488583636033607224698318675318085/Q,\qquad
  R=10^{-13}.
$$
We will perturb the two initial parameters by at most $R$. On the tail use the coordinates
$$
 x=(k-1,p,F-1/2,G+\omega),\qquad z=\omega-\bar\omega .
$$
Then $x'=Ax+g(x,z)$, with
$$
 A=\begin{pmatrix}
 0&1&0&0\\ -3/2&0&1&0\\ -\bar\omega&0&0&1\\ -1/2&0&-1&0
 \end{pmatrix},
 \qquad g=(0,-3x_1^2/2-x_1^3/2,x_1(x_4-z),-x_1x_3).
$$
The characteristic polynomial is $\lambda^4+5\lambda^2/2+\bar\omega\lambda+2$. Let $a\in(0.28,0.31)$ be the unique positive solution of
$$
       16a^2((5/4+2a^2)^2-2)=\bar\omega^2.
$$
Existence follows by substitution at the endpoints, and the left side is strictly increasing where it is nonnegative and $a>0$. With
$$
 b^2=5/4+a^2-\bar\omega/(4a),\qquad
 c^2=5/4+a^2+\bar\omega/(4a)
$$
the roots are $-a\pm ib,a\pm ic$, where $b,c>1.1$. All four have modulus below $1.3$. For the stable and unstable projections $P_s,P_u$,
$$
    \|e^{At}P_s\|,\ \|e^{-At}P_u\|\le400 e^{-at}\qquad(t\ge0).
$$
Indeed the eigenvectors $(1,\lambda,\lambda^2+3/2,\lambda^3+3\lambda/2+\bar\omega)$ form a matrix of norm at most $20$. Its inverse has norm at most $20$ as well. In the monomial basis, each row of the inverse is the coefficient vector of a Lagrange polynomial, of norm at most $2.3^3/(0.56\cdot2.2^2)$ in the sum norm by the root separations. Converting the two highest powers to the displayed basis multiplies this bound by at most $3$.

For $|x_*|\le3R,\ |z|\le R$ prescribe the stable projection of the starting state to be $P_s x_*$. On $t\ge0$ consider
$$
 x(t)= e^{At}P_s x_*+
 \int_0^t e^{A(t-v)}P_s g(x(v),z)\,dv
 -\int_t^\infty e^{A(t-v)}P_u g(x(v),z)\,dv.                           \tag{2}
$$
In the norm $\sup e^{at/2}|x(t)|$, the closed ball of radius $B=2\cdot10^{-10}$ is invariant. Indeed the right side has norm at most
$400(3R)+400(8+4)(2B^2+RB)<B$.
Its Lipschitz constant in $x$ is at most $400(8+4)(5B+R)<1/2$. Thus the solution depends continuously on the starting data and has initial value $P_s x_*+U(x_*,z)$ with
$$
    U\in\operatorname{ran}P_u,\qquad |U|\le400\cdot4(2B^2+RB)<1.3\cdot10^{-16}.
$$

For the stable subspace put $v=a^2+b^2,\ h=3/2-v$ and
$$
   B_*=\begin{pmatrix}
           -h& 2a&1&0\\
           -\bar\omega-2av&-h-4a^2&0&1
        \end{pmatrix}.
$$
This matrix has norm at most $4$ and annihilates exactly the stable subspace. On that subspace the first coordinate solves $x_1''+2a x_1'+v x_1=0$, giving the two rows by substitution in $Ax$. Consequently the terminal requirement for the finite segment is exactly
$$
                       B_* x_*= B_* U(x_*,z).                         \tag{3}
$$
In particular the right hand side is bounded by $5.2\cdot10^{-16}$. When (3) holds, $x_*=P_s x_*+U$ since the difference belongs to both subspaces.

## 3. Finite segment and the checked polynomial bounds

Take $n=896$ steps of physical size $\ell=1/8$ up to $s=112$. For $0\le j<n$ let $q_j:[0,1]\to\mathbb R^5$ and $V_j:[0,1]\to\mathbb R^{5\times5}$ be the polynomials constructed in `poly`. They have degrees at most $40,20$, respectively. They start at $q_j(0)=y_j,\ V_j(0)=I$, where
$$
    y_0=(0,\bar p,0,0,\bar\omega),\qquad
    y_{j+1}=q_j(1),\qquad M_j=V_j(1).
$$
The fifth coordinate of each $q_j$ is constant. The checks establish the inequalities
$$
 \begin{split}
  &|q_{j,1}|\le2.4,\quad |q_{j,2}|\le3,\quad |q_{j,3}|,|q_{j,4}|\le2,
       \quad \|V_j\|\le20,\quad \|M_j\|\le3,\\
  &|q_j'-\ell f(q_j)|\le10^{-28},\qquad
       \|V_j'-\ell Df(q_j)V_j\|\le10^{-12}.                           \end{split} \tag{4}
$$
These estimates are uniform on the full local interval. To detail the verification, all coefficients are integers divided by $Q$. At order $i+1$, the recurrence takes the coefficient of order $i$ of the indicated right side divided by $i+1$, rounding down to this grid. The auxiliary coefficients of $k^2$ in the recurrences are also rounded down. The variational equations for a column $(u,v_1,w,r,e)$ before multiplication by $\ell$ are
$$
 (v_1,\ w-3k^2 u/2,\ Gu+kr+e,\ -Fu-kw,\ 0).
$$
The checks use absolute coefficient sums. For $V_j$, at each degree the sum of the maximum absolute entry of each column bounds the matrix norm. The contribution to either residual from its computed low orders is less than $10^5/Q$. Indeed rounding the divided coefficients costs at most $5\sum_{i=1}^{40} i/Q$ in coefficient sum, and using a rounded $k^2$ can cost at most $41\cdot(3/2)\cdot20/Q$ before the factor $\ell$, by the checked bounds on the sums for the other factor.

At degrees at least $40$ in the state residual the absolute sum is bounded by $\ell$ times the sum of the absolute coefficients at those degrees of
$p,F,k^3/2,kG,kF$, with all input coefficients made nonnegative before multiplying. At degrees at least $20$ in the variational residual the same procedure uses the matrix coefficient majorant of $2+3k^2/2+|k|+|G|+|F|$, where the absolute values denote coefficientwise magnitudes. The coefficient of $k$ is needed at most once per row. The code computes these two high-degree bounds with numerator names `yerr` and `verr`, each with denominator $2\ell^{-1}Q^3$. Thus (4) follows directly from the integer tests.

Write $x(y)=(y_1-1,y_2,y_3-1/2,y_4+y_5)$, with linear part $D_x$. The routine `terminal` computes a rational matrix $\widehat B$ approximating $B_*D_x$ by bisection of the equation for $a$ to width $1/Q$, then using the displayed formulas for $B_*$. Its last two columns coincide. Let $\widehat B_4$ be its first four columns. We have
$$
 \|\widehat B_4-B_*\|\le100/Q,\qquad
 |x(y_n)|<10^{-13},\qquad |\widehat B_4 x(y_n)|<2\cdot10^{-22}.          \tag{5}
$$
For the first estimate, $5/4+2a^2-\bar\omega/(4a)$ has derivative of magnitude below $2$ on the isolating interval. Computing $v$ with two additional grid roundings thus gives error at most $4/Q$, which yields the stated bound in both rows. The last two estimates are integer checks, allowing one grid unit for the rounded matrix-vector product.

Let $\mathcal F_\ell$ be the flow of $f$ over one physical step. For $|u|\le R$,
$$
   \mathcal F_\ell(y_j+u)=y_{j+1}+M_j u+e_j(u),
                   \qquad |e_j(u)|\le 10^{-23}.                        \tag{6}
$$
Indeed the trial path $q_j+V_j u$ has residual bounded by
$10^{-28}+10^{-12}R+4\ell(20R)^2$.
The coefficient $4$ bounds the quadratic Taylor remainder divided by the squared increment on this tube, including the cubic term. On its $0.01$-neighbourhood the Lipschitz bound for $f$ is at most $11$. The comparison error is bounded by the residual times $e^{11/8}<4$, which is less than $10^{-23}$. This also prevents exit from the tube and proves existence for the entire step.

## 4. A checked inverse estimate

For unknowns $u_i\in\mathbb R^5$, $0\le i\le n$, consider
$$
 u_0\in\operatorname{span}\{e_2,e_5\},\qquad
 u_i=M_{i-1}u_{i-1}+v_i\quad(1\le i\le n),\qquad
 \widehat B u_n=w .                                                  \tag{7}
$$
Here $e_i$ are standard basis vectors. The checked bound is
$$
       \max_i |u_i|\le 10^4\sum_{j=1}^n |v_j|+30 |w|.                   \tag{8}
$$
For clarity define $\Psi(i,j)=M_{i-1}\cdots M_j$ for $i\ge j$ with $\Psi(i,i)=I$, and
$$
 W_i=\Psi(i,0)[e_2\ e_5],\quad Q_j=\widehat B\Psi(n,j),\quad
 H=(Q_0 W_0)^{-1},\quad Z_i=W_i H .
$$
The direct solution is
$$
       u_i=Z_i w+\sum_{j=1}^n D_{ij}v_j,\qquad
       D_{ij}=\mathbf1_{\{i\ge j\}}\Psi(i,j)-Z_i Q_j .
$$
In this formula the first term is zero for $i<j$. The code checks invertibility and bounds on the subgrid of all multiples of $4$ including $0,n$. It computes $D_{ij}$ also for $j=0$ on that grid. To recover the full bound, let $i_0$ be $i$ rounded down and $j_0$ be $j$ rounded up to the subgrid. Then $Z_i=\Psi(i,i_0)Z_{i_0}$. Also
$$
   D_{ij}=\Psi(i,i_0)D_{i_0j_0}\Psi(j_0,j)
         +\mathbf1_{\{i\ge j,\ i_0<j_0\}}\Psi(i,j).
$$
The extra term occurs only for a span of at most three steps. Each outer transfer has norm at most $3^3=27$. Thus if $C_D,C_Z$ bound the subgrid norms, $27^2C_D+27,\ 27C_Z$ bound the full norms. The two integer checks give respectively at most $10^4,30$.

All matrix centers in this calculation are integer arrays divided by $2^{768}$. Each carries an absolute error radius in the induced infinity norm on the same grid. For a product with centers $A_1,A_2$ and radii $r_1,r_2$, the radius includes
$\|A_1\|r_2+\|A_2\|r_1+r_1r_2$ plus a grid unit per output column from rounding and an extra grid unit for rounding the radius. Subtraction adds the radii. For the inverse, the code first proposes a matrix $C$ by the two-by-two formula on the center. It checks $r=\|I-(Q_0W_0)C\|<1/2$ by the same procedure, so the inverse exists and its distance from $C$ is bounded by $2r\|C\|$. These rules verify (8) using only finite integer operations.

## 5. Existence by matching

On the closed product of the node balls $|u_i|\le R$, form a continuous map by solving (7) with $v_{j+1}=e_j(u_j)$ and terminal data
$$
 \begin{split}
  x_*&=x(y_n+u_n),\qquad z=(u_n)_5,\\
  w&=-\widehat B_4 x(y_n)+(\widehat B_4-B_*)x_*+B_* U(x_*,z).
 \end{split}
$$
Here $|x_*|\le3R$ by (5), so the tail construction applies and $|w|<6\cdot10^{-16}$. By (6), (8) the image has radius at most
$$
                   10^4\cdot896\cdot10^{-23}+30\cdot6\cdot10^{-16}<R .
$$
Brouwer's fixed point theorem yields a solution. At a fixed point, (6) gives exact matching of all steps, including the constant fifth coordinate. The terminal equation in (7) is precisely (3). Hence the finite solution continues to the decaying half-line solution, and the two initial parameter ranges follow from the checked data. This proves the assertion in Section 1.

## 6. Geometry, signs and balance laws

Let $T_s=kN$, $N=iT$ with an arbitrary initial unit tangent, and $D=\tfrac12 I-\omega i$. Define
$$
                    X=D^{-1}(G T-F N).
$$
By (1), $(GT-FN)'=T/2-\omega N$. Hence $X_s=T,\ X(0)=0$, and $F=-DX\cdot N$. The actual rotation coefficient is **negative**, $b=-\omega$. The position is odd in $s$ and $X+N\to0$ exponentially at the positive end, while $X-N\to0$ at the negative end. In particular both limits are unit circles centered at the origin, traversed with opposite orientations. The time-dependent curve
$$
          (1+2t)^{1/4}\exp(-i\omega\tau) X(s),\qquad
                       \tau=\tfrac12\log(1+2t)
$$
has the free elastic normal velocity by the cubic scaling of the force. Its tangential velocity only relabels the curve. In the normalized arclength coordinate the velocity of material labels is $-G$, which tends to $+\omega$ on the positive end and $-\omega$ on the negative end.

There are independent integral checks on the signs. Write $Q_X=X\cdot T,\ H_X=X\cdot N$, and $\mathcal S=k^2T/2+pN$. Then $\mathcal S'=F N$, so
$$
    (\det(X,\mathcal S)-k)'=Q_X F,\qquad
    (X\cdot\mathcal S)'=k^2/2+H_X F .
$$
The first primitive goes from zero to $-1/2$ on the positive half, and the second goes from zero to zero. Since $F=-H_X/2+\omega Q_X$, we get
$$
 \int_0^\infty Q_XF=-1/2,\qquad
 \int_0^\infty(F^2-k^2/4)=-\omega/2,\qquad
 \int_0^\infty(kF-1/2)=\omega .
$$
The last equality uses $G'=1/2-kF$. In particular the convergent excess integral is
$$
     \int_0^\infty\big(F^2-kF/2-(k^2-1)/4\big)=-\omega .               \tag{9}
$$

## 7. Closed curves with the limiting instantaneous drift

For each large $S>0$, interpolate the curvature from $k$ to $1$ using a fixed smooth cutoff on $[S,S+1]$, and keep curvature $1$ thereafter. Reconstruct by arclength starting from the same initial position and tangent. On the terminal circular arc $X=C-N$ for a constant vector $C$. Choose $l\in[S+1,S+1+2\pi]$ with $X(l)\cdot T(l)=0$, which is possible since this product equals $C\cdot T(l)$.

Reflect the first arc backwards about the line through zero normal to $T(l)$ to extend it to $[0,2l]$. The reflection fixes $X(l)$, and the matching is smooth there by the constant-curvature circle. Now $X(2l)=0$. Extend by $X(2l+s)=-X(2l-s)$ up to $4l$. Both joins at zero are smooth, including the periodic one, since the original curve has an odd extension across the center. These are closed immersed curves of turning number zero. The four pieces have equal integrals of $k^2,F^2,kF$. Their curvature and stress are bounded uniformly in $S$, and the number of zeros stays bounded since the tail eventually stays positive and (1) has analytic solutions.

In the following calculation all variables are physical, with $L=4l$, $E=\int k^2/2$, $m^2=2E/L$ and $P=mL$. Put $c_L=\int(k^2-1)=O(1)$. By exponential convergence, the cutoff costs $o(1)$ in each excess integral from Section 6. Thus $\int(kF-1/2)=4\omega+o(1)$ and
$$
 \begin{aligned}
 \int F^2-\frac{m^2}{2}\int kF
 &=\int\big(F^2-kF/2-(k^2-1)/4\big)
        -\frac{c_L}{2L}\int(kF-1/2)\\
 &=-4\omega+o(1).
 \end{aligned}
$$
For the actual smooth flow starting at any one of these curves, $E_t=-\int F^2,\ L_t=\int kF$. Hence at the initial instant
$$
                   P_t=\frac1m\left(-\int F^2+\frac{m^2}2\int kF\right)
                         \longrightarrow 4\omega>0 .
$$
This construction gives arbitrarily long circular portions with a positive product drift in bounded transition regions. The [dynamical argument](LogarithmicClosedFlow.md) controls these transitions for unbounded time by choosing a nearby initial curve.
