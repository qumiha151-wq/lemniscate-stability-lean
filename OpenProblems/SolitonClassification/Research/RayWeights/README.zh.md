# 长段两端的指数估计

沿用[长段能量](../RayEnergy/README.zh.md)中的记号，物理弧长为 $s=r^3$，$L\le r\le R$。这里 $R$ 是换元后的右端点，物理长度是 $R^3$。

## 直接积分两个二次型

令 $P=A-Z/10000$，$J=Z-A/10000$。记 $D(i,j)=\exp((i^4-j^4)/4)$。由 $\dot P\ge2P/3$、$\dot J\le-2J/3$ [分别向两端积分](../../SolitonClassification/Ray/TwoWeights.lean)，得到

$$
P(r)\le P(R)D(r,R)^2,\qquad J(r)\le J(L)D(L,r)^2.
$$

两式允许 $P$ 或 $J$ 取负值。因为 $E\le2(P+J)$，[逐点估计](../../SolitonClassification/Ray/RadialEnvelope.lean)为

$$
E(r)\le18 q^2D(r,R)^2+\frac{q^2}{500000}D(L,r)^2 .
$$

对 $L\le i\le j\le R$，进一步[积分角度](../../SolitonClassification/Ray/AngleTransport.lean)可得

$$
|\theta(j^3)-\theta(i^3)|\le15q\,[D(L,i)+D(j,R)] .
$$

## 对射击构造的两个推论

1. **角度符号。** 若 $10qL^4\le1$，由[指数尾界](../../SolitonClassification/Ray/FadePowers.lean)可得对 $L\le r\le R/2$，$|k(r^3)|\le1/r$，$|v(r^3)|\le1$。[`Launch.middle`](../../SolitonClassification/Ray/SignedMiddle.lean) 因而补齐[初始角度论证](../RayLaunch/README.zh.md)的两个长段条件。固定初值盒后，存在 $\delta>0$ 和 $H$，对每条留在约束内且 $R\ge H$ 的轨道，若 $\sigma F(0)=a_0/1000$，则 $\sigma\theta((R/2)^3)<-\delta$。这里 $a_0$ 是初始曲率的半宽，$\sigma=\pm1$。
2. **换向入口。** 若 $u(R)=q$，[`Strip.inlet`](../../SolitonClassification/Ray/StressEntry.lean) 给出 $0.31q\le a,b,c\le0.35q$ 且 $|d|\le 0.01$。所以 $bc-a^2(1+d)/2>q^2/30$。按支撑坐标定义，这个量等于归一化应力与归一化位置点积的相反数。该结论用于换向处的冻结方程。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.RayWeightsAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 68 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/RayWeightsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 461 个声明，其中 313 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
