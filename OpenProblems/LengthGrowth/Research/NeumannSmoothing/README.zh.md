# 任意正时间的全部空间导数

[`System.Evolution.orders`](../../LengthGrowth/TwoEnds/NeumannSmoothing.lean) 证明在每个 $0<a\le T$ 上，固定区间曲率 $V$、弧长斜率 $P$ 和输运 $B$ 的所有空间导数都在 $[a,T]\times[0,1]$ 联合连续。两端的 $V$ 为偶延拓，$P,B$ 为奇延拓，所有阶的端点条件同时成立。

## 从一阶开始

[固定区间方程](../FixedNeumann/README.zh.md)已经给出 $V_z=dP$。若 $V$ 有 $r\ge1$ 阶空间正则性，[斜率与输运](../../LengthGrowth/TwoEnds/NeumannParity.lean)以及[两个低阶源项](../../LengthGrowth/TwoEnds/NeumannSources.lean)都有 $r-1$ 阶正则性。这个起点只需要一阶数据。

## 高频衰减

在频率 $\xi_j=(j+1)\pi$ 的频带 $N\le\xi_j\le 2N$ 上，[正交性与贝塞尔不等式](../../LengthGrowth/TwoEnds/NeumannBessel.lean)配合[反复分部积分](../../LengthGrowth/TwoEnds/NeumannProjection.lean)，得到[受迫项平方和](../../LengthGrowth/TwoEnds/SourceBands.lean)至多为 $C N^{4-2r}$。

取 $0<s<a$，已知较大时间段 $[s,T]$ 上的 $r$ 阶估计。利用 $d^{-4}$ 在该段的正下界、系数方程和[四阶衰减](../../LengthGrowth/TwoEnds/NeumannGain.lean)，在 $[a,T]$ 上有

$$
 \sum_{N\le\xi_j<2N}\xi_j^{r+1}|c_{\xi_j}(t)|\le C' N^{-1/2}
$$

对充分大的 $N$ 成立。对[二进频带](../../LengthGrowth/TwoEnds/NeumannShell.lean)求和收敛，有限个低频带由[紧区间上的连续性](../../LengthGrowth/TwoEnds/CosineMajorant.lean)控制。

## 恢复曲率

[级数逐阶求导](../../LengthGrowth/TwoEnds/CosineSynthesis.lean)保留两端的奇偶条件。[余弦系数唯一性](../../LengthGrowth/TwoEnds/CosineUniqueness.lean)与[零均值级数](../../LengthGrowth/TwoEnds/NeumannExpansion.lean)给出[完整恢复](../../LengthGrowth/TwoEnds/NeumannRecovery.lean)，其中零频的空间均值单独加回。每一步将正则性从 $r$ 提升到 $r+1$，取 $s=a/2$ 即可归纳。

## 接续证明

[逐点曲率方程](../NeumannClassical/README.zh.md)从全部余弦系数恢复每个正时间和每个空间点的时间导数。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.NeumannSmoothingAudit`。本组 14 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1129 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/NeumannSmoothingAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 3672 个声明，其中 2542 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
