# Applying the small radial basin in the original material coordinates

Let \(X\) be a forward smooth periodic immersion satisfying the free elastic normal equation, with material period \(P\). Suppose there is a center \(O\in\mathbb C\) and an increasing smooth initial label \(q\), with \(q'>0\) and \(q(y+2\pi m)=q(y)+P\), such that

\[
 X(0,q(y))=O+R_0(1+h_0(y/m))e^{iy}.
\]

Assume \(R_0,m>0\), \(h_0\) is smooth and \(2\pi\)-periodic, and \(\sum_n(1+|n/m|)|\widehat h_0(n)|<2^{-22}\). The actual length measured over the original material period then satisfies \(L(t)^4/t\to 2(2\pi m)^4\).

The Lean entry is sharp_length_from_initial_parametrization in LengthGrowth.RadialWiener.Coefficients. The label and center occur solely in data for the initial curve. The proof uses the fixed pullback \(Y(t,y)=X(t,q(y))-O\). Positivity and the periodic degree-one relation preserve the signed geometry and material length. Since \(q\) and \(O\) are fixed in time, the pulled-back motion is again the pure elastic normal equation. The finite family of spatial jets required at time zero remains continuous under both changes, so the forward immersion satisfies the precise hypotheses of InitialPolar.sharp_length. The conclusion is transferred back to the original length.

The contraction assumption still concerns the initial profile. General initial curves without such a small polar representation lie outside this theorem.
