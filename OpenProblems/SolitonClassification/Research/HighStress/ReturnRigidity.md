# Quantitative rigidity of the return

Use the closed-period notation of [the finite remainders](ClosedPeriodRemainders.md). Write $\Lambda=L/A$ and let $a$ be the scaled length of the distinguished arc in that proof. Parametrize the complementary piece by scaled arclength $Y:[0,l]\to\mathbb R^2$, with $a+l=\Lambda$. Take $e$ in the direction of its displacement. We have
$$
       a\ge 2/\omega-C\delta^2,\qquad
       \langle Y(l)-Y(0),e\rangle\ge 2D-C\delta^2.
$$
For the first inequality use $f_t\ge\cos$ on the comparison interval in the integral lower bound. The second is the endpoint projection in that proof. Thus if $\Lambda\le 2/\omega+2D+\zeta$, then for every $0\le s\le l$,
$$
 \begin{aligned}
     |Y(s)-Y(0)-s e|^2 &\le 2s(\zeta+2C\delta^2),\\
     |Y(l)-Y(s)-(l-s)e|^2 &\le 2(l-s)(\zeta+2C\delta^2).
 \end{aligned}
$$
The estimate requires no subsequence. In particular a length excess of order $A^{-4/3}$ in scaled coordinates gives an $O(A^{-2/3})$ uniform positional error on this part of the curve.

Indeed the projection deficit of either subarc is nonnegative by the speed bound, and their sum is at most $\zeta+2C\delta^2$. Expand the squares and use that the two chord lengths are at most $s$ and $l-s$. Equality at zero total deficit forces a straight segment parametrized at unit speed.

[DiameterReturn.lean](../../SolitonClassification/DiameterReturn.lean) proves the two estimates for any real inner product space from a unit speed bound in the metric sense, a displacement lower bound, an arc lower bound and a total upper bound. It also proves exact rigidity. The production of those inputs from a similarity profile is an analytic argument in the linked note.
