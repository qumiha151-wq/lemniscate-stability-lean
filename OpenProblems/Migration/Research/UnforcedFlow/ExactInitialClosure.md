# Closure error of the 500-mode initial curve

For the exact angle `ExactInitial.initialAngle`, including its two dyadic corrections, let
\[
T(x)=e^{i\theta(x)},\qquad g=(2\pi)^{-1}\int_0^{2\pi}T(x)\,dx.
\]
The endpoint `ExactInitial.discarded_le_1296e36` gives \(|g|\le 1.296\times10^{-33}\).

The certificate uses a complex trigonometric polynomial \(G\) with frequencies from
\(-10000\) to \(10000\) and coefficient denominator \(2^{155}\).
Its unscaled residual has integer Fourier coefficients from \(-10500\) to \(10500\):
\[
S(x)=2^{270}\bigl(G'(x)+i\theta'(x)G(x)-1\bigr).
\]
The angle contributes derivative coefficients with denominator \(2^{115}\).
After multiplying by a monomial to remove negative exponents, the complex residual equation
becomes two polynomial identities over the integers. The certificate checks evaluation at
\(2^{384}\) and bounds each possible error coefficient by less than that radix.
An integer root divides the constant coefficient. Successive division by the indeterminate
proves that both error polynomials vanish. Blocks of at most 256 coefficient pairs keep
these reductions small enough for the kernel.

Periodicity gives \(\int_0^{2\pi}(TG)'=0\). Therefore \(g=-2^{-270}\langle TS\rangle\).
Since \(|T|=1\), Cauchy–Schwarz and Parseval bound \(|g|^2\) by the sum of squares of
the real and imaginary integer residual coefficients divided by \(2^{540}\).
The exact numerator is

```text
6040945263893380476028243149674027057860434196061664760599467265980355120965538292771304164711424
```

The inequality concerns the initial curve. The subsequent motion and the two height
inequalities in the migration question require additional estimates.
