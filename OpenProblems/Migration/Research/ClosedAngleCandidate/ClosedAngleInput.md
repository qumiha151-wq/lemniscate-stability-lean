# An exactly closed, constant-speed initial curve near the numerical candidate

The file `closure500.angle.json` specifies a real trigonometric polynomial \(\theta_0\) of degree 500, two real dyadic coefficients determining the centre, and two correction functions \(g_1(x)=\sin x\), \(g_2(x)=\cos(24x)\). Let \(\theta_c\) denote the polynomial including both dyadic centre corrections. The calculation identifies a unique \(q=(q_1,q_2)\) in the box \(\|q\|_\infty\le 10^{-100}\) for which
\[
  \left\langle e^{i(\theta_c+q_1g_1+q_2g_2)}\right\rangle=0.
\]
Here brackets denote the mean over \(0\le x\le 2\pi\). With \(\theta_*=\theta_c+q_1g_1+q_2g_2\), integration of \(8(\cos\theta_*,\sin\theta_*)\) defines an exactly closed analytic immersion of constant material speed 8. Its winding is zero because \(\theta_*\) is periodic. A translation may be chosen to give the position mean zero.

## Certified quadrature

For \(\theta(x)=a_0+\sum_k(a_k\cos kx+b_k\sin kx)\) and \(|\Im x|\le h\), the imaginary part has absolute value at most
\[
   \sum_k (|a_k|+|b_k|)\sinh(kh).
\]
During computation of the dyadic centre both variable coefficients have absolute value less than \(1/1000\). Adding \(\sum_j \cosh(k_jh)/1000\), where \(k_1=1,\ k_2=24\), bounds the imaginary part at every such centre. Calling this total \(M\), one has \(|e^{i\theta}|\le e^M\) in the strip. The differentiated integrands have the additional factor at most \(\cosh(24h)\).

For a periodic function with absolute bound \(B\) on this strip, shifting the contour of its Fourier coefficients to the upper or lower edge gives \(|c_k|\le B e^{-|k|h}\). The average on an equally spaced grid retains only coefficients whose indices are multiples of the grid size \(N\). Thus the absolute error of the grid mean is at most \(2B/(e^{Nh}-1)\). Here \(N=65536\) and \(h=1/200\). Arb encloses the Fourier evaluation at every grid node, the complex exponential, the numerical sum and the strip error in the mean and its two real derivatives. The stored polynomial coefficients and dyadic centre are treated exactly on input.

## Closing the curve

Let \(F(q)\in\mathbb R^2\) consist of the real and imaginary parts of the tangent mean. The first derivatives are \(\langle i g_j e^{i\theta}\rangle\). At the final centre the computation gives
\[
 \|F(0)\|_\infty\le 3\cdot10^{-125},\qquad
 \|(DF(0))^{-1}\|_\infty\le12.104351 .
\]
All scalar entries of all second derivatives are bounded in absolute value by one on the real parameter plane because \(|g_j|\le1\). Consequently for \(\|q\|_\infty\le r\) the matrix norm of \(DF(q)-DF(0)\) is at most \(4r\). The map \(q\mapsto q-(DF(0))^{-1}F(q)\) has Lipschitz constant at most \(4(12.104351)r\) and moves the origin by at most \(12.104351(3\cdot10^{-125})\). For \(r=10^{-100}\) these bounds give a strict contraction of the closed box into itself. Its fixed point gives the stated initial curve.

For \(\|v\|_X=\sum_{n\in\mathbb Z}(1+n^2)|v_n|\), each of the two real basis functions has \(X\)-norm \(1+k_j^2\). The initial angular error therefore obeys
\[
                    \|\theta_*-\theta_c\|_X\le579\cdot10^{-100}.
\]
This bound applies at the initial slice. The migration problem additionally requires an error enclosure for the time integration through a later positively separated slice.

The procedure is in `certified_angle_input.py`. Independent forward computations from the centre use `explicit_angle_replay.py`. The spectral-position method constructs the initial position by taking the periodic primitive of the constant-speed tangent. The two solvers use the mean-zero translation convention when reconstructing height.

