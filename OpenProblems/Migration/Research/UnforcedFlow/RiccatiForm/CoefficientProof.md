# Spectral proof for the entire migration example by polynomial coefficients

All 454 physical time subdivisions have a continuum spectral bound that can be checked without sampling the ideal Riccati matrix on a space–time grid. On 98 subdivisions the upper bound is the curvature-only square completion. On the other 356 the three exact Fourier polynomials below give the bound. The minimum reserve on these 356 subdivisions, after all transfers and upward rational rounding, is $2704547042/10^{12}$ on subdivision 135, indexed from zero. The free migration and the explicit positive-penalty migration retain a separation greater than $0.01083435$ under this alternative comparison. [Curvature-only cases and separation](EarlyFallback.md) · [Physical Jacobi estimate](../ClockJacobiTransport.md)

## Uniform control throughout each time slab

Write $x$ for the spatial angle and put the original normalized time coordinate equal to $\cos t$. A time basis function $T_j(\cos t)$ is the sum of the temporal modes $j$ and $-j$ divided by two when $j>0$. Extend the one-sided spatial coefficient list by complex conjugation. This yields finite two-variable Laurent polynomials on the torus, valid on the whole closed time slab.

Use the exact angular derivative fields $v,w,j$ in units of the slab's recorded length scale $r$, with each spatial derivative acting on mode $k$ by $ik/r$. Denote the Riccati witness entries by $c,b,a$ and their spatial derivatives in those units by $c',b',a'$. The residuals of the two desired diagonal constants and the off-diagonal zero are

$$
\begin{aligned}
d_0 &=39/40+3w^2+(7/2)vj+(5/4)v^4+c'-b^2,\\
d_1 &=-1/40-(5/2)v^2+a'+2b-a^2,\\
d_{01}&=b'+c-ba .
\end{aligned}
$$

For a polynomial $P$, put $A(P)=\sum_{m,k}(|\Re P_{mk}|+|\Im P_{mk}|)$. Its evaluation has absolute value at most $A(P)$ at every point of the torus. Thus $\epsilon=\max(A(d_0),A(d_1))+A(d_{01})$ bounds the error in both diagonal dominance inequalities. The ideal margin is at least $1/40-\epsilon$. The Lean proof treats evaluation as an algebra homomorphism and derives both inequalities for real-valued fields from this coefficient norm. [Fourier evaluation and spectral margin](../../../Migration/RiccatiFourierForm.lean)

## Exact arithmetic

The integer centers of the nine input fields use a common denominator $F=2^{42}$. The program charges the complete sum of the absolute real and imaginary rounding errors in each field. For a center of coefficient norm at most $a$ and error $e$, multiplied by a center of norm at most $b$ and error $f$, the product error is at most $af+be+ef$. This follows from submultiplicativity of the coefficient norm. All error arithmetic uses rational numbers. The three center residuals have common denominator $40F^4$.

For the center products, let $K,T$ enclose the spatial and temporal degrees of every resulting residual term. The first checker maps mode $(m,k)$ to $m(2K+1)+k$ modulo $N=(2T+1)(2K+1)$. This is injective on the output rectangle. Substituting a power of two $B$ for the spatial variable and $B^{2K+1}$ for the temporal variable in the ring of integers modulo $B^N-1$ therefore encodes every product. The program chooses $B/2$ strictly larger than the a priori sum of absolute numerator coefficients of each output plus one. Adding $B/2$ to every output digit before decoding recovers each signed coefficient with no carry. This proof uses separate real and imaginary polynomials. No evaluation of trigonometric functions is needed. [Integer checker](coefficients.py) · [Exact coefficient sums and rational errors](coefficient-records.xz.b64)

A second checker rounds the input coefficients independently and uses ordinary polynomial multiplication over the integers. It can compute one temporal coefficient at a time while multiplying the spatial polynomials. It checks equality of the three integer sums before division by $40F^4$. [Independent multiplication](check_products.py)

## Transfer to the true geometry

The certificate includes 181 ideal slabs, numbered 46 through 226. The 178 slabs used for the coefficient bound exclude 219, 220 and 223. They contribute 356 consecutive-in-pairs physical subdivisions. The remaining 49 ideal slabs, or 98 physical subdivisions, use the curvature-only estimate. The Lean kernel checks the precise indices in the joint list.

Four nonnegative costs on each of the 356 subdivisions cover the ideal polynomial residual, change from the ideal angular polynomial to the Radau reference, conversion to the closed reference's arclength coordinate, and curvature change to the trial curve. For the metric cost, write $V,W,J$ for bounds on the reference curvature and its first two derivatives, in units of $r$, and $\alpha,\beta,\gamma$ for bounds on their errors. The common diagonal loss is at most

$$
\max\!\left(\tfrac52(2V+\alpha)\alpha,\ 
3(2W+\beta)\beta+\tfrac72[V\gamma+(J+\gamma)\alpha]+5(V+\alpha)^3\alpha\right).
$$

The first reference change uses the independent Fourier coefficient transport bound recorded as `loss`. The metric cost uses the three `normal_vw_bounds` divided by $r,r^2,r^3$ and the three `metric_error_normalized` entries. The last cost uses the closed reference's curvature and gradient bounds, its two curvature-box widths, and the reduced Jacobi quadratic form. All decimals are bounded by the larger of their exact printed and binary64 values. The four costs are independently rounded upward to multiples of $10^{-12}$. The verifier reads the source tables without consulting the original gridded Riccati errors or the original remaining margins. [Real metric transfer](../../../Migration/RiccatiMetricTransfer.lean) · [Reduced form](../../../Migration/RiccatiTubeLoss.lean) · [Every row and reserve in Lean](../../../Migration/RiccatiMixedCertificate.lean)

The fixed geometric reference, curvature enclosures, source estimates, smoothing and comparison with the true solution are still inputs from the migration proof. The coefficient products are checked by external integer arithmetic. Lean verifies the continuum spectral implication, the diagonal perturbation inequality, the 454-row partition and the arithmetic of the reserves. [Original comparison](../UnforcedTube.md) · [Kernel audit](CoefficientVerification.json)

## Reproduction

A fresh repository checkout contains all inputs for this alternative spectral proof. From this directory run the command below to reconstruct the 181 witness archives, the original angular path, and the six original tables. The decoder checks the archived chunks, the hashes of the 362 integer witness arrays and every reconstructed witness file. The independently implemented ordinary-polynomial computation matched all 543 integer coefficient sums on these 181 slabs. [Input decoder](witness_archive.py) · [Archived spectral inputs](WitnessData/index.json) · [Independent check](IndependentProductVerification.json)

~~~sh
python witness_archive.py --to FROZEN
~~~

With the original coefficient and geometry files in `FROZEN`, run from this directory. The first invocation builds all 181 ideal certificates. The last command checks the committed Lean table against the certificates and the authenticated geometry inputs. The independent multiplication accepts a list of slab indices.

~~~sh
python coefficients.py --inputs FROZEN --start 46 --stop 227 --output coefficients.json
python check_products.py --inputs FROZEN --records coefficients.json --sliced 46 67 226
python combine_coefficients.py --inputs FROZEN --records coefficients.json --output ../../../Migration/RiccatiMixedCertificate.lean --check
~~~

From the Migration project root, run `lake build Migration.RiccatiMixedCertificate`. The exact finite coefficient transcripts are also supplied in LZMA/base64 form for the last check. [Input and table verifier](combine_coefficients.py)
