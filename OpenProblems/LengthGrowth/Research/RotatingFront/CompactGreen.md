# Fourteen transitions suffice for the Green estimates

Consider the nominal finite segment of [the rotating profile](RotatingFront.md).
This proof replaces the large Green matrix calculation in Section 4. It uses
fourteen adjacent transitions, fifteen diagonal blocks and running scalar
maxima. The local polynomial tests of Section 3 remain unchanged.

Run `python -B exact_green.py` alongside [front_data.py](front_data.py).
The two shooting integers, Taylor coefficients and terminal test are the same
as in [check_front.py](check_front.py). All matrix products below use
integers and exact common denominators. In particular, the Green test has
no rounding, interval propagation or numerical inverse.

## A projected transition law

Use the maximum norm on vectors and the maximum absolute row sum on
matrices. Write $n=896$, let $M_0,\ldots,M_{n-1}$ be the nominal step matrices
and let $B$ be the prescribed two-row terminal matrix in five coordinates.
Put $\Phi(i,j)=M_{i-1}\cdots M_j$ if $i>j$, with $\Phi(j,j)=I$ and
$\Phi(i,j)=0$ when $i<j$. The injection $J(a,b)=(0,a,0,0,b)$ selects the
two adjustable coordinates. Define
$$
 Q_j=B\Phi(n,j),\qquad R=Q_0 J,\qquad H=J R^{-1},
 \qquad Z_i=\Phi(i,0)H,\qquad D(i,j)=\Phi(i,j)-Z_i Q_j.
$$
The check below includes $\det R\ne0$. The terminal identities are
$BZ_n=I$ and $BD(n,j)=0$. For $j>0$, both $D(0,j)$ and $Z_0$ take
values in the starting plane. Forcing on step $j$ arrives at node $j+1$,
so the forcing columns required in [Matching](Matching.md) are
$D(i,j+1)$. Their recursion follows from
$\Phi(i+1,j+1)=M_i\Phi(i,j+1)+{\bf1}_{i=j} I$.

For $j\le k\le i$,
$$
                 D(i,k)D(k,j)=D(i,j).
$$
Indeed $\Phi(i,k)Z_k=Z_i$, $Q_k\Phi(k,j)=Q_j$ and $Q_kZ_k=I$.
The crossed terms in the product therefore leave exactly $-Z_iQ_j$.

## Checks at the fifteen anchors

The anchors are $s_a=64a$ for $0\le a\le14$. The tests are
$$
\begin{aligned}
 \|Z_{s_a}\|&\le1,
 &\quad \|I-Z_{s_a}Q_{s_a}\|&\le4,\\
 \left(\max_{b<a}\|Z_{s_b}\|\right)\|Q_{s_a}\|&\le2,
 &\quad \|D(s_{a+1},s_a)\|&\le
 \begin{cases}141/100 & a=0,\\6/5 & 1\le a<14.\end{cases}
\end{aligned}
$$
The empty maximum is zero. The running maximum proves the bound $2$ for
all strictly backward pairs. Every strictly forward transition is a product
of at most fourteen adjacent ones. Its norm is at most
$(141/100)(6/5)^{13}<16$, which also covers the diagonal.

Here are the exact scales used in the program. Let $q=2^{128}$, $d=q^{64}$.
The integer matrices `coarse[a]`, `W[a]` and `Q[a]` represent
$$
 d\Phi(s_{a+1},s_a),\qquad
 d^a\Phi(s_a,0)J,\qquad qd^{14-a} Q_{s_a},
$$
respectively. Thus `Q[0]` times `W[0]` equals $S=qd^{14}R$.
The program forms $\Delta=\det S\ne0$ and
$U_a=\texttt{W[a]}\operatorname{adj}(S)$, called `Z[a]` in the code. Then
$$
 Z_{s_a}=\frac{qd^{14-a}}{\Delta}U_a,\quad
 D(s_a,s_a)=\frac{\Delta I-U_a\,\texttt{Q[a]}}{\Delta},\quad
 D(s_{a+1},s_a)=
 \frac{\Delta\,\texttt{coarse[a]}-U_{a+1}\,\texttt{Q[a]}}{d\Delta}.
$$
Before processing $a>0$ the integer `prefix` equals
$\max_{b<a}\|U_b\|d^{a-1-b}$. Consequently the backward test is exactly
$d\cdot\texttt{prefix}\cdot\|\texttt{Q[a]}\|\le2|\Delta|$.
All inequalities can be checked by multiplication and bit shifts.

## Interpolation between anchors

Let $l=64\lfloor i/64\rfloor$ and $r=64\lceil j/64\rceil$. The left and
right products are proper prefixes and suffixes, including empty ones.
Their measured norms are
$$
                 \|\Phi(i,l)\|\le21,\qquad\|\Phi(r,j)\|\le28 .
$$
They are computed by a forward and a backward sweep in each cell. The
additional local test bounds every consecutive subproduct in a single
cell by $8700$. For this test split the word recursively into two halves.
Let $A$ and $C$ be the full transition matrices of the left and right halves
in time order. Let $(f,g,u)$ bound all prefix, suffix and consecutive
subproduct norms of the left half, and $(h,k,v)$ those of the right.
Then the combined bounds are
$$
 \left(\max(f,h\|A\|),\ \max(k,\|C\|g),\ \max(u,v,hg)\right).
$$
Every subword crossing the cut uses a left suffix followed by a right
prefix. A one-step leaf uses $\max(1,\|M_i\|)$ for all three quantities.
In `short` all three bounds and the full product have common denominator
$q^{\text{word length}}$.

Finally, the identity
$$
 D(i,j)=\Phi(i,l)D(l,r)\Phi(r,j)+{\bf1}_{l<r}\Phi(i,j)
$$
follows from the product law for $\Phi$ and the definitions. If $l<r$ and
$j\le i$, then $j,i$ are in the same cell. If $i<j$ the correction vanishes.
The strict backward estimate therefore gives
$21\cdot2\cdot28+8700=9876$ when $l<r$.
For $l\ge r$ the bound is $21\cdot16\cdot28=9408$.
Also $\|Z_i\|\le21$. These imply the required bounds $10000$ and $30$.

## Formal scope

* [RotatingChain](../../LengthGrowth/ActualFlow/RotatingChain.lean) proves
  the transition identities and converts the projected formula into the
  exact forcing and terminal columns.
* [RotatingCompact](../../LengthGrowth/ActualFlow/RotatingCompact.lean)
  establishes the norm transfer from the fourteen adjacent transitions
  and the scalar and local checks to all entries.
* [RotatingCells](../../LengthGrowth/ActualFlow/RotatingCells.lean)
  proves the one-step and concatenation rules for subword bounds.
* [RotatingAdjugate](../../LengthGrowth/ActualFlow/RotatingAdjugate.lean)
  constructs the two-dimensional inverse on the adjustable plane.
  `Chain.exactColumns` has the type needed for the columns field of the
  nominal table when $B$ is the dyadic boundary composed with extraction.

These Lean results are conditional on the displayed norm and determinant
checks for the nominal matrices. The integer evaluation and identification
of its data with the nominal Lean functions remain external. No Python
assertion is used as a Lean axiom.
