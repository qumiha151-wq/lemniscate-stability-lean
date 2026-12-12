# A single exact-turn arc determines the Bernoulli cover

Let $X$ be a smooth closed plane immersion parametrized by arclength. Let $T=X_s$, $N=JT$, $k$ be signed curvature and $F=k_{ss}+k^3/2$. Suppose $-F$ is the normal component of an infinitesimal similarity with zero angular coefficient, allowing arbitrary translation and dilation coefficients at input.

**Theorem.** Suppose $l<r$ are joint zeros of $k$ and $F$. If $k$ has one weak sign on the intervening arc and its total signed turn there is $3\pi/2$ or $-3\pi/2$ with the corresponding sign, then the entire profile is a Bernoulli lemniscate, possibly multiply covered. Both endpoints are at its dilation center. There is no condition on the bending energy, crossing pattern, symmetry, force away from the endpoints or the displacement $X(r)-X(l)$.

The [physical theorem](../../SolitonClassification/ExactTurnPhysical.lean) is `ClosedSimilarity.ClosedUnitFrenetCurve.bernoulli_of_exact_turn`. The proof uses a comparison in arclength with a known solution at equal tangent angle. The sign of $kF-5k^4/18$ is unrestricted here. The [global cubic comparison](GlobalCubicComparison.md) treats that sign as a hypothesis.

## The model along the actual curve

The closed profile has positive dilation $a$. Translate its center to the origin and take the sign $k\ge0$ by plane reflection if necessary. Write
$$
 v=k_s,\quad P=X\cdot N,\quad Q=X\cdot T,\quad
 F=-aP,\qquad F_s=akQ,\qquad Q_s=1-kF/a.
$$
Let $x(l)=0$ and $x_s=2k/3$. Thus $x(r)=\pi$. A constant interval for $x$ would have $k=v=F=P=0$ there. Uniqueness for the support equation would give a straight line, contradicting periodicity of $Q$. Consequently $x$ is strictly increasing and $0<x<\pi$ throughout the open arc. This permits tangential zeros of the actual curvature.

For $p=\sqrt{6a/5}$ set
$$
 K=\sqrt{3p\sin x},\qquad v_B=p\cos x,\qquad
 F_B=\frac5{18}K^3,\qquad Q_B=\frac{5Kv_B}{6a}.
$$
In particular $K>0$ in the interior. The first integral $v_B^2+K^4/9=6a/5$ gives
$$
 F_B^2\le\frac56 aK^2.
$$
Differentiating in actual arclength gives
$$
 K_s=\frac{k v_B}{K},\qquad (v_B)_s=-\frac29 kK^2,\qquad
 (F_B)_s=akQ_B,\qquad (Q_B)_s=\frac{k}{K}-\frac{kF_B}{a}.
$$
Only the comparison curvature occurs in denominators. [Model derivatives and bounds](../../SolitonClassification/ExactTurnModel.lean)

## The comparison identity

Define
$$
 U=(k^2-K^2)/2,\qquad V=F-F_B,\qquad M=V(v-v_B)-aU(Q-Q_B).
$$
Then $U_s=k(v-v_B)$ and $V_s=ak(Q-Q_B)$, so the products containing both gradient differences cancel. The remaining terms are
$$
 M_s=V^2+\frac{2(aU^2-F_B U V)}{K(k+K)}.
$$
Crucially the mixed term contains only the known model force. With $R=K(k+K)$ we have
$$
 2aR M_s=(2aU-F_B V)^2+(2aR-F_B^2)V^2.
$$
Since $k\ge0$, the second coefficient is at least $7aK^2/6>0$. Thus $M_s\ge0$, with equality only when $k=K$ and $F=F_B$. The comparison function $M$ itself has no singular denominators and is continuous up to both endpoints. The four joint zero conditions give $M(l)=M(r)=0$. It follows that $M=0$ on the whole arc and both model identities hold in the interior. [Comparison in Lean](../../SolitonClassification/ExactTurnComparison.lean)

## From one arc to the entire physical curve

The identity $F=5k^3/18$ now holds throughout the open interval, with $k>0$ there. Differentiating it gives $aQ=5kv/6$. By continuity $Q(l)=Q(r)=0$. Together with $P(l)=P(r)=0$ this proves the center visits without assuming them. Differentiating once more gives $v(l)^2=6a/5$. The [calibrated marker](../../SolitonClassification/ExactTurnMarker.lean) and [global uniqueness](../../SolitonClassification/CenteredBernoulliMarker.lean) therefore yield the explicit [Bernoulli cover](../../SolitonClassification/BernoulliPhysicalCover.lean).

The Lean proof includes both curvature signs and excludes a zero dilation coefficient from closure. [Kernel verification](ExactTurnVerification.json) records the source and compiled-object hashes. The theorem alone does not force a profile with arbitrary turning data to contain such an arc.
