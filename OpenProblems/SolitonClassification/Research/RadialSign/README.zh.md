# 长径向段的角度符号

[`Shot.support_face`](../../SolitonClassification/Ray/SupportMargin.lean) 直接用弧长方程确定参数盒两个面上的角度符号。这个步骤可以跳过线性化方程的求逆和傅里叶积分。

## 能量恒等式

取 [`Shot`](../../SolitonClassification/Ray/SupportShot.lean) 中的解

$$
k'=v,\quad v'=F-k^3/2,\quad F'=kG,\quad G'=1-kF,\quad \theta'=k,
\qquad v(0)=G(0)=\theta(0)=0.
$$

对任意常数 $\beta$，记 $z=\theta-\beta$。选取

$$
Q=zv'-kv-\tfrac12(G+kv)z^2 .
$$

[求导并配方](../../SolitonClassification/Ray/AngleFlux.lean)得

$$
-Q'=\tfrac12 v^2+\tfrac12(v+\tfrac52 k^2z)^2+
(\tfrac12-\tfrac{27}8k^4)z^2+\tfrac12(vz)^2 .
$$

其中 $(G+kv)'=1+v^2-k^4/2$，恰好消去 $kF$。当 $|k|\le 1/2$ 时，右侧至少为 $v^2/2+z^2/4$。

## 从初值到中点

取 $0<T\le M$ 和 $\beta=\theta(M)$。若 $[0,M]$ 上 $|k|\le1/2$，在 $[0,T]$ 上 $|v(s)|\ge ds$ 且 $d>0$，[分两段比较](../../SolitonClassification/Ray/FluxComparison.lean)得到

$$
\theta(M)v'(0)+d^2T^3/6\le k(M)v(M).
$$

设 $\sigma=\pm1$，$\sigma F(0)=b>0$。在短段上要求 $|F(s)-F(0)|\le b/4$ 和 $|k(s)|^3\le b/2$。于是 $\sigma v'\ge b/2$，可取 $d=b/2$。由[两侧通用估计](../../SolitonClassification/Ray/RadialFaces.lean)，若 $k(M)v(M)<b^2T^3/48$，则

$$
\sigma\theta(M)<-bT^3/96 .
$$

这里的结论有明确的适用条件。将它用于直径极限构造，还要证明长段的曲率界及中点小量，并控制过渡段与回程的角度。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.RadialSignAudit`。本组 6 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 29 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/RadialSignAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 218 个声明，其中 149 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
