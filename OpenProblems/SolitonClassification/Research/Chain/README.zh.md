# 直径穿越怎样拼接

[极限分类](../../SolitonClassification/Limits/DiameterChain.lean) · [相邻段公式](../../SolitonClassification/Limits/Alternation.lean) · [计数上界](../../SolitonClassification/Limits/Counting.lean) · [周期求和公式](../Duration/README.zh.md) · [核验记录](verification.json) · [原研究稿第 2 节](../HighStress/DiameterChains.md)

采用[椭圆与直径定理](../Limits/README.zh.md)的记号。给定高应力极限 $Y,W$，若 $Y(0)\ne0$，运动始终在椭圆上。以下考虑 $Y(0)=0$ 的情形，记

$$
\mathcal C=\{t:Y(t)=W(t)=0\},\qquad
H(t)=\sqrt{|Y(t)|^2+3\gamma|W(t)|}.
$$

此处 $H(t)$ 是极限运动的半径函数，与取极限前的最大应力区分。

## 每一次穿越

每个 $W\ne0$ 的连通分支恰有一个[中心时刻](../../SolitonClassification/Limits/PassageCenters.lean) $c$，满足 $Y(c)=0$。令 $h_c=\sqrt{|W(c)|}/\omega$，$d_c=\gamma h_c$，$e_c=W(c)/|W(c)|$。在闭区间 $[c-h_c,c+h_c]$ 上有[显式公式](../../SolitonClassification/Limits/PassageFormula.lean)

$$
Y(t)=\gamma(t-c)e_c,\qquad W(t)=\frac{\gamma}{3}\big(h_c^2-(t-c)^2\big)e_c .
$$

因此轨迹从 $-d_c e_c$ 穿过原点到达 $d_c e_c$，速率为 $\gamma$。在此区间上 $H=d_c$，两端应力为零。

## 相邻段

在 $\mathbb R\setminus\mathcal C$ 的每个连通分支内，[至少有一次穿越](../../SolitonClassification/Limits/NoPureRay.lean)，而且所有位置和应力向量都在[同一条过原点的直线](../../SolitonClassification/Limits/UniqueLine.lean)上。对该分支内相邻的两个中心时刻 $c<c'$，

$$
e_{c'}=-e_c,\qquad c'-c=h_c+h_{c'}+|d_{c'}-d_c| .
$$

中间的[径向连接段](../Radial/README.zh.md)以速率 1 运动。半径相等时两次穿越直接相接。若一端相邻的是 $\mathcal C$ 中的点，[首段或末段](../../SolitonClassification/Limits/EndGap.lean)的连接时间等于该次穿越的半径。

## 允许无限多个穿越段

- $H$ 在全实轴上是 [1-Lipschitz](../../SolitonClassification/Limits/ReachLipschitz.lean) 的。若两时刻的半径不同，在它们之间可以各找到一个保留原半径的零应力点。比较这两点的位置就得到估计。
- 所有穿越段至多可数，和任意长度为 $L$ 的闭区间相交的各段[半径之和](../../SolitonClassification/Limits/RadiusSum.lean)至多是 $\gamma(L+4/\omega)/2$。半径至少为 $d>0$ 的相交段至多有 $2+L\gamma/(2d)$ 个，计入仅在端点相交的段。
- 在不经过 $\mathcal C$ 的紧区间中只会遇到[有限次穿越](../../SolitonClassification/Limits/LocallyFinite.lean)。如果不同的中心时刻趋于有限值，则其半径趋于零，极限属于 $\mathcal C$。
- 在 $\mathcal C$ 之外，除去[至多可数的端点](../../SolitonClassification/Limits/Interfaces.lean)，每个时刻都在穿越段或径向连接段的内部。

这些是极限必须遵守的拼接条件。哪些半径序列和闭集 $\mathcal C$ 能通过原方程实现，仍需研究。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.ChainAudit`。本轮 19 个模块经 Lean 4.33.1 编译，无警告。依赖图共 276 个模块，已有依赖按哈希复用。[公理核查](../../SolitonClassification/Limits/ChainAudit.lean)覆盖所导入的 `ClosedSimilarity.Limits` 中 705 个声明，其中 547 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
