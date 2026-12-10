# Small-curvature shortening and the turning number

Let $X$ be a smooth closed unit-speed plane similarity profile with positive dilation coefficient $a$, angular coefficient $b$, and center $O$. Write $k$ for signed curvature and $F=k_{ss}+k^3/2$ for the force. In the normal gauge the arclength element has rate $kF\,ds$.

**Every noncircular closed profile with nonzero turning has a shortening open arc in every band $|k|<\varepsilon$, for every $\varepsilon>0$.** This includes pure dilators and rotating expanders, at every energy. [AlignedTurning.lean](../../SolitonClassification/AlignedTurning.lean)

If some band satisfies $kF\ge0$ throughout, then a noncircular profile has $b=0$ and zero total turning. There is a simple inflection at $X(t)=O$. Its antipodal arclength parameter $t+L/2$ also visits $O$, and the entire parametrized curve satisfies

$$
X(2t-s)=2O-X(s).
$$

The closed-curve theorem allows arbitrary covering multiplicity. Every joint zero of curvature and force on a noncircular profile satisfying the sign condition is a simple inflection at the center. [AlignedInflection.lean](../../SolitonClassification/AlignedInflection.lean) · [AlignedTurning.lean](../../SolitonClassification/AlignedTurning.lean)

## Proof

The preceding rotation obstruction first gives $b=0$. A noncircular profile has curvature of both signs. For $\phi=\max(\varepsilon-|k|,0)$ the continuous periodic function $k+\phi F$ has the strict sign of $k$ wherever $k\ne0$. At a zero of this function we therefore have $k=F=0$. Such a zero exists between the two strict signs. [Rotation obstruction](RotatingShortening.md)

Set $P=(X-O)\cdot N$ and $Q=(X-O)\cdot T$. At a joint zero $t$, $F=-aP$ gives $P(t)=0$. If in addition $k'(t)=0$, the state $(k,k',P,Q)$ agrees there with the straight-line solution $(0,0,0,Q(t)+s-t)$. Uniqueness for the polynomial ODE gives agreement for every $s$, contradicting periodicity of $Q$.

It remains to show $Q(t)=0$. Near $t$ the auxiliary function $H=F+k^3$ has the strict sign of $k$ on each side of the simple zero. At $t$, $H=H'=0$. A twice differentiable function that changes sign at a horizontal zero has vanishing second derivative there. Since $F'=akQ$, direct differentiation gives

$$
0=H''(t)=a\,k'(t)\,Q(t).
$$

Thus $Q(t)=P(t)=0$ and the inflection is at $O$. Arclength reversal about this instant, composed with the spatial half turn about $O$, preserves the polynomial profile equation and the initial state. ODE uniqueness gives the displayed physical symmetry and $k(2t-s)=-k(s)$. Integrating over a symmetric full period gives zero total turning. Evaluating the physical symmetry at $t-L/2$ and using periodicity gives the second center visit. [AlignedInflection.lean](../../SolitonClassification/AlignedInflection.lean) · [AlignedTurning.lean](../../SolitonClassification/AlignedTurning.lean)

## Primitive profiles have two inflections where curvature changes sign

The following additional consequence uses the preceding Lean theorems and the elementary period argument given here. Put $E=\{s:k(s)=F(s)=0\}$. On a sign-aligned noncircular profile, $E$ is nonempty, closed and periodic. Every one of its members is a simple curvature zero, so $E$ is discrete. At a curvature zero outside $E$, continuity makes $F$ strictly of one sign nearby, and the band hypothesis makes $k$ weakly of the same sign there. Thus curvature changes sign precisely on $E$. On any component of its complement the sign is weakly constant. Indeed, a zero in that component has $k''=F\ne0$, and the one-sided sign condition forces $k'=0$. Such a zero is isolated by Taylor's formula. Together with the simple zeros in $E$, this gives finitely many curvature zeros on each compact interval.

Fix consecutive elements $s_0,s_1$ of $E$ and write $d=s_1-s_0>0$. At each member $t$ of $E$ the arclength reflection $s\mapsto 2t-s$ reverses $k$ and $F$ and preserves $E$. Reflection about $s_1$ therefore takes $s_0$ to the next element $s_1+d$. Reflecting successively in both directions gives $E=s_0+d\mathbb Z$. Physical half-turn symmetry about $O$ at both $s_0$ and $s_1$ gives $X(s+2d)=X(s)$. Any period of $X$ must translate $E$ to itself and hence is an integer multiple of $d$. An odd multiple would interchange the two strict curvature signs next to consecutive inflections. The least positive period of the parametrized immersion is therefore $2d$.

In a primitive period the profile consists of two returning arcs based at the center, exchanged by the spatial half turn and reversal of arclength. They have equal length and equal bending energy. Each has weakly one-signed curvature, with opposite signs on the two arcs. This argument allows additional self-intersections or zeros at which curvature touches zero on an arc. The existence of a certified center and half-turn, and the nonzero-turn shortening theorem above, are checked in Lean. The enumeration of consecutive inflections in this paragraph is a written corollary.

## An equivalent shooting problem with one initial parameter

Fix the dilation $a>0$ and choose the centered inflection where the curvature increases. Translation, rotation and an arclength shift set $X(0)=0$ and $T(0)=(1,0)$. The sole free initial parameter is the positive slope $v_0$. Solve

$$
k'=v,\qquad v'=-k^3/2-aP,\qquad P'=-kQ,\qquad Q'=1+kP,
\qquad (k,v,P,Q)(0)=(0,v_0,0,0).
$$

The preceding argument gives the following exact written characterization. A sign-aligned noncircular profile arises precisely when this trajectory reaches $k(d)=P(d)=Q(d)=0$ at a time $d>0$ with $k\ge0$ on $[0,d]$. The cost of finding $d$ is an event search along the one-parameter family. A second initial shooting parameter for the angular separation of the ends is unnecessary.

For sufficiency, reconstruct $T$ by the Frenet equation and integrate $X'=T$. Its support coordinates solve the same linear system for $P,Q$ with zero initial values, so $X(d)=0$. At either endpoint $k=P=Q=0$ the polynomial ODE extends smoothly by reflection: $k,P,Q$ are odd and $v$ is even about the endpoint. On position this gives a half turn about the origin, hence a smooth closed profile of period $2d$. Both endpoint slopes are nonzero by uniqueness of the straight-line solution. If the slope is $v_*$, Taylor's formula gives $k(t+h)=v_*h+o(h)$ and $F(t+h)=(av_*/3)h^3+o(h^3)$, since $F'=F''=0$ and $F'''=2av_*$ there. Thus $kF>0$ on each nearby punctured arc. At an interior zero of the nonnegative curvature, $k'=0$ and $F=k''\ge0$. Equality would give the straight-line solution, so $F>0$ nearby. Reflection supplies the corresponding sign on the second arc. Compactness of one period now gives some $\varepsilon>0$ for which $kF\ge0$ throughout $|k|<\varepsilon$. This characterization leaves the admissible values of $v_0$ to be determined.

The sign condition remains a hypothesis when deducing the global symmetry. Whether all least-energy noncircular profiles satisfy it remains open.
