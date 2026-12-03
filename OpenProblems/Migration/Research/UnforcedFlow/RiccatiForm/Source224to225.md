# Exact angular derivatives and source intervals 224–225

For a finite quadrant of integer cosine/Fourier coefficients, let $U(t,x)$ denote its unrounded trigonometric polynomial over the original source denominator. If the root length is $p/q$ and the spatial order is $m$, the field assembled by the rounding checker has exact value

$$\left(\frac{q}{p}\right)^m\partial_x^m U(t,x).$$

Lean proves this equality for every finite list, natural order $m$, and real $t,x$, with positive grid, source denominator and root numerator. Multiplication by $i$ rotates the integer pair $(r,v)$ to $(-v,r)$, which differentiates its real Fourier mode in the angular argument. Termwise differentiation of the finite sum supplies the ordinary iterated derivative. [Source-to-derivative theorem](../../../Migration/FourierSourceDerivative.lean)

The registered ratio and error numerators for the nine fields on each of intervals 224 and 225 follow by kernel computation from the archived integer inputs. On both intervals the full matrix margin follows under the three centered residual coefficient bounds stated in the corresponding theorem. [Interval 224](../../../Migration/FourierSource224Bounds.lean) · [Interval 225](../../../Migration/FourierSource225Bounds.lean) · [Input conversion and reproduction](Source226.md) · [Kernel verification](Source224to225Verification.json)
