# The cost of an extra curvature zero

Let $X$ be a smooth closed planar similarity profile with zero angular coefficient, period $L$ in arclength and positive dilation coefficient $a$. Use the origin at the dilation center. Write $k$ for signed curvature, $P=X\cdot N$ and $Q=X\cdot T$, and $F=k_{ss}+k^3/2=-aP$.

**Theorem.** Suppose $k(l)=P(l)=Q(l)=0$. Between $l$ and any different arclength parameter where curvature vanishes, the integral of $|k|$ is strictly larger than $\pi$. If the total absolute curvature on the closed curve is at most $4\pi$, then $k$ has no zeros in either open half period based at $l$. In particular this holds whenever
$$
 U=L\int_0^L k^2\,ds\le16\pi^2.
$$
The conclusion includes tangential zeros and requires no global sign condition on the elastic force.

## Proof

The initial slope cannot vanish. Otherwise uniqueness applied to $(k,k_s,P,Q)$ would give the straight-line state $(0,0,0,s-l)$, contrary to periodicity. Thus the curvature has strict sign just to the right of $l$. Choose the first zero $r$ up to any given later zero by compactness, and reflect the plane to make $k>0$ on $(l,r)$.

Write $\theta(l)=0$, $\theta_s=k$. Assume for a contradiction that $\theta(r)\le\pi$. Fix $s\in(l,r)$. Differentiating in $t$ gives
$$
 \frac{d}{dt}\big[P(t)\cos(\theta(s)-\theta(t))-Q(t)\sin(\theta(s)-\theta(t))\big]
 =-\sin(\theta(s)-\theta(t)).
$$
This is strictly negative on $(l,s)$. The expression starts at zero and ends at $P(s)$, so $F(s)>0$. Now
$$
 W=k_s\sin\theta-\tfrac12 k^2\cos\theta,\qquad W_s=F\sin\theta>0
$$
on $(l,r)$. But $W(l)=0$ and $W(r)=k_s(r)\sin\theta(r)\le0$. This proves the strict lower bound. The total absolute curvature to any later zero is no smaller. The reflection identity $k(2l-s)=-k(s)$ gives the bound on the other side of $l$ as well.

The same reflection fixes the second center visit at $l+L/2$, where curvature also vanishes. Each half of the period carries half of $\int|k|$. Any additional zero on one half would require more than $\pi$ of absolute turn from each end. This gives $\int|k|>4\pi$ on the full period and hence $U>16\pi^2$ by Cauchy–Schwarz.

## Verification and connection to the low-energy argument

[CenteredFirstTurn.lean](../../SolitonClassification/CenteredFirstTurn.lean) proves the first-turn lower bound in both directions. [CenteredHalfSign.lean](../../SolitonClassification/CenteredHalfSign.lean) proves the half-period reduction and strict sign alternative. The [kernel audit](CenteredHalfSignVerification.json) records the compiled modules.

These results establish the one-curvature-lobe step in [the analytic centered comparison](AnalyticCentered.md). The further estimates in that argument and [the half-arc contraction](HalfArcContraction.md) are separate. The proof of the strict cost uses zero angular coefficient in the inference from $P<0$ to $F>0$.
