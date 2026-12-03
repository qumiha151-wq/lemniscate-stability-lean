# Recognizing an analytic curvature and testing a return

Let $k$ be a nonconstant real-analytic function on the real line with period
$L$. Put $F=k''+k^3/2$, $f=k^2$, $g=k'$ and
$h=kF''-k'F'+k^3F$. Write $D=fg'-f'g$. Then $k$ is the
signed arclength curvature of a periodic similarity support with dilation rate
$a>0$ if and only if both of the following conditions hold.

1. The Wronskian of the three functions $f,g,h$ vanishes on the real line.
2. At some point $s$, $D(s)\ne0$ and $(hg'-h'g)(s)/D(s)>0$.

On a small interval about $s$, the Wronskian identity gives
$h=af+bg$ with constant coefficients. Analytic continuation gives that
identity on the whole line. Reconstruction then gives a periodic support.
The project theorem is `ClosedSimilarity.IntrinsicRecognition.analytic_anchor_iff`.

For a whole-line nonconstant physical support with fixed rates $a>0,b$, a
single point also detects a curvature period $P$. Pick any phase $s$.
The curvature has period $P$ if and only if
$k^{(j)}(s+P)=k^{(j)}(s)$ for every $0\le j\le6$.
Indeed, the matching derivatives determine the same support state at the two
phases. Uniqueness for the autonomous support equation gives agreement
throughout the real line. For $P>0$, if the integral of $k$ over the period
is an integer multiple of $2\pi$, the support yields a smooth closed
unit-speed immersion satisfying the similarity equation.
See `ClosedSimilarity.JetSampling.periodic_iff_one_match` and
`ClosedSimilarity.JetSampling.closed_of_one_match`.

At the fixed rates $a=b=1$, two whole-line supports agree in their marked
derivatives through order five and have sixth derivatives $0$ and $-2$.
This proves sharpness for determining an arbitrary marked state at known
rates. Sharpness of the one-orbit period test would additionally require two
phases of one trajectory. See `ClosedSimilarity.JetSampling.fixed_rates_five_insufficient`.

These results test supplied curvature data. Enumerating every closed profile
requires determining all data that pass the period and turning conditions.
