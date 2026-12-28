# Quantitative decay and the sharp length coefficient for every nonzero winding

Consider a smooth closed immersed plane curve moving by the normal free elastic flow. Write $L$ for length, $k$ for signed curvature, $n$ for the turning number, $E=\frac12\int k^2\,ds$, $U=2LE$, $m=(2\pi n)^2$, and $d=U-m$.

**Theorem.** Suppose $|n|\ge 1$ and at any one time $s\ge0$,
$$
                     d(s)\le 8\pi+12\sqrt{1+16n^2}.
$$
Then
$$
                     \lim_{t\to\infty} \frac{L(t)^4}{t}=2m^2 .
$$
In particular $L(t)/t^{1/4}\to 2^{1/4}2\pi |n|$. With the starting slice taken as time zero, put $T=(2L(0))^4/(36m^2)$. The proof gives
$$
            0\le d(t)\le d(0)\left(\frac T{T+t}\right)^{1/18000}.
$$
This exponent is uniform in $n$ and the initial data. No optimality of the decay exponent is claimed.

[Lean theorem from the given flow](../../LengthGrowth/ActualFlow/NashSharp.lean) · [Kernel audit](NashSharpVerification.json)

## The part of the projection that measures dissipation

Use $F=k_{ss}+k^3/2$, $J=\int kF\,ds=L'$, $D=\int F^2\,ds=-E'$. The key quantity is
$$
                Y=L^4(LD-EJ)=-\tfrac12 L^4 d'.
$$
We will show $Y\ge m^2d/1000$ throughout the sublevel set. The previous [inward sign estimate](../NashDeficit/NashDeficit.md) already ensures that the flow stays there. It also gives $d\le2m$.

Normalize a single slice by a constant dilation to unit length. All four quantities $U,m,d,Y$ are unchanged. On this slice set $\mu=2\pi n$, $u=k-\mu$, $Q=\int u_s^2$, $I=\int u^4$. Thus $\int u^2=d$. For $d>0$, put $z=I/d^2$ and $q=Q/d$. The [periodic sign inequality](../../LengthGrowth/ActualFlow/NashDeficitTurn.lean) implies, for $r=\sqrt{1+16n^2}$,
$$
 q-\tfrac12 dz \ \ge\ 3(z-r)^2-48n^2\ \ge\ -\tfrac{487}{400}m .
$$
The last inequality uses $\pi>3.14$.

Rather than discarding the change of $U$, keep it in the exact identity
$$
               \int(F-Uk/4)^2=Y+U^3/16 .
$$
The test function $4\mu-k$ cancels the third centered moment. Integration by parts yields
$$
 X=4\int(4\mu-k)(F-Uk/4)=3m^2+10md+d^2+4(Q-I/2).
$$
The previous lower bound and Cauchy–Schwarz therefore give
$$
 3m^2+\tfrac{513}{100}md+d^2\le X,\qquad
 X^2\le(9m+d)\big[(m+d)^3+16Y\big].
$$
Subtract $(9m+d)[(m+d)^3+16m^2d/1000]$ from the square of the lower bound. The difference equals
$$
       \frac{md}{10000}(26360m^2+23009md-17400d^2)\ge0.
$$
The quadratic in $d$ is concave and positive at both ends of $[0,2m]$. This proves the stated gain. At a zero of $d$ in the interior of the time interval, $d'=0$ by minimality.

[Exact projection](../../LengthGrowth/ActualFlow/NashProjection.lean) · [Polynomial inequality](../../LengthGrowth/ActualFlow/NashCoercivity.lean) · [Unscaled physical slice](../../LengthGrowth/ActualFlow/NashPhysicalGap.lean)

## Physical time and the limit

Since $L'^2\le 2ED=-(E^2)'$, a time interval $[a,t]$ satisfies
$$
        (L(t)-L(a))^2\le(t-a)(E(a)^2-E(t)^2).
$$
If $L(t)>2L(0)$, choose $L(a)=L(t)/2$. The inequality then gives $L(t)^4\le4U(a)^2 t$. As $U(a)\le U(0)\le3m$, both cases imply
$$
        L(t)^4\le36m^2(T+t),\qquad
        d'(t)\le-\frac{d(t)}{18000(T+t)} .
$$
Hence $(T+t)^{1/18000}d(t)$ is nonincreasing, even if the length itself is not monotone. In particular $d\to0$.

The [previous sharp length theorem](../../LengthGrowth/ActualFlow/MulticoverSharpLength.lean) requires $\sqrt U\le 2\pi|n|+3/5$ at the starting time. This holds as soon as $d<1$. Restart the flow there and apply the theorem. For any fixed restart time $a$, $(t-a)/t\to1$, so the coefficient is unchanged in the original time. The same translation argument removes all restrictions before the first admissible slice. Both time translations are on the actual parametrized immersion.

[Physical decay](../../LengthGrowth/ActualFlow/NashPower.lean) · [Restart and limit](../../LengthGrowth/ActualFlow/NashRestart.lean)

The Lean result here gives the quantitative oscillation bound and the limit of $L^4/t$. The [fixed-circle theorem](../../OneTurn/OneTurnFlow/RoundTheorem.lean) also gives smooth convergence under the deficit condition above. Without an entry condition, [the global counterexamples](../../LengthGrowth/TwoEnds/AllTurnLimits.lean) grow faster than the fourth-root rate.
