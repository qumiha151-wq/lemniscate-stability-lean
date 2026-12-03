# Mean curvature and excursions for closed and complete similarity profiles

Let $c$ be either signed fourth root of $2$, let $x=k/c$ and $y=cF$, and normalize the dilation coefficient to one. Every periodic support orbit with positive period and nonpositive mean $x$ attains $x<-693/800$. A closed curve of total turning zero therefore satisfies

$$
\min k<-\frac{693}{800}\,2^{1/4},
\qquad
\max k>\frac{693}{800}\,2^{1/4}.
$$

The angular rate $b$ is arbitrary. Both extrema occur during the chosen period. The conclusions also apply to every sufficiently long zero-turn segment of a bounded complete support solution. In that statement, bounded position and curvature suffice.

## A finite-interval identity

Use the rational parameters

$$
a=\frac{693}{800},\qquad \alpha=\frac{22}{25},\qquad
\beta=\frac{101}{200},\qquad t=\frac{42389}{32320}.
$$

Set $D(x,y)=(y-\alpha x-\beta)^2+2\beta(x+a)(x-t)^2$. Both terms are nonnegative throughout the half-space $x\ge-a$. Expanding and collecting terms gives

$$
y^2-x^2+2\alpha(1-xy)-2\beta(y-x^3)=D(x,y)-Kx+\delta,
\quad K=\frac{1712566057}{5171200000},\quad
\delta=\frac{2941747}{827392000000}.
$$

Write $P=X\cdot N$, $Q=X\cdot T$, $v=k'$ and $F=-P-bQ$. The dilation and rotation stress scalars are $S_D=vP+k^2Q/2$ and $S_R=vQ-k^2P/2-k$. The support equations give

$$
J=-c^2(S_D+bS_R)+2\alpha(Q-bP)-2\beta c v,
\qquad J'=D(x,y)-Kx+\delta .
$$

Thus if $x\ge-a$ on $[l,r]$, then

$$
\delta(r-l)\le J(r)-J(l)+K\int_l^r x(s)\,ds.
$$

On a full period the stress difference vanishes. Remaining in this half-space would require mean $x\ge\delta/K=2941747/274010569120>0$. Taking both signs of $c$ proves the stated zero-turn result. [Finite-interval and periodic Lean theorems](../../SolitonClassification/MeanCurvatureBarrier.lean)

On a bounded complete orbit, the support ODE gives a uniform bound for $v$ from the bounds for $k,P,Q$. Thus the polynomial $J$ has bounded oscillation. The finite-interval inequality requires strictly positive integrated normalized curvature on every interval of length greater than this oscillation divided by $\delta$ that stays in $x\ge-a$. Applying this to both orientations gives the zero-turn window assertion. [Complete-orbit Lean theorems](../../SolitonClassification/MeanCurvatureWindows.lean)

## How close the bound is to the limit of the three moment identities

Over a period the stress identities give $E[y^2]=E[x^2]$, $E[xy]=1$ and $E[y]=E[x^3]$, with $E$ denoting arclength average. The following four-point moment model shows that these three identities and $E[x]=0$ permit $x\ge-0.86626$. The gap to the proved constant is $10^{-5}$. The model is an auxiliary probability distribution.

Choose $A=43313/50000$, $v=142/125$ and $B=v/A$. Let $X$ take values $-A,B$ with probabilities $B/(A+B), A/(A+B)$. Then $E[X]=0$, $E[X^2]=v$ and $E[X^3]=m=v(B-A)$. With an independent equiprobable sign $Z$, set $Y=X/v+m+Z\sqrt d$, where

$$
d=v-1/v-m^2=\frac{32183828187527259529}{1300753259755859375000000}>0 .
$$

Direct averaging yields $E[Y]=m$, $E[XY]=1$ and $E[Y^2]=v$. An improvement past $0.86626$ must use additional information about physical orbits. [Four-point moment calculation](../../SolitonClassification/MeanCurvatureMoments.lean)
