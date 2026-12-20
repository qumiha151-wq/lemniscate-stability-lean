# 小交角双点的奇偶律

设 $H$ 是归一化后的最大应力。固定绝对转数 $N\ge1$ 和相对应力下界 $\delta>0$。对于所有满足 $\min|S|\ge\delta H$、取最短正周期、且 $H$ 充分大的闭合相似轮廓，存在**只依赖 $N,\delta$ 的同一个常数** $K>1$，可按实际切线的夹角 $\alpha$ 将双点分为两类。记一个周期有 $2M$ 个拐点。

| 转数 | 小交角双点 $\lvert\sin\alpha\rvert<1/K$ | 其余双点 $\lvert\sin\alpha\rvert\ge 1/K$ |
| --- | ---: | ---: |
| 奇数 | $0$ | $M(N-1)$ |
| 偶数 | $M$ | $M(N-2)$ |

每个小交角双点都满足

$$
K^{-1}\le H^{2/3}|\sin\alpha|\le K .
$$

因此 $N=2$ 时所有交角都趋向于零，但每个有限应力下的交点仍然横截。定理不要求镜面对称。

## 证明入口

- [`angle_theorem`](../../SolitonClassification/Counting/AngleTheorem.lean) 同时给出适用于全体轮廓的常数和高应力门槛。[`AngleCount`](../../SolitonClassification/Counting/GeometricAngles.lean) 记录总数、小交角双点数和每个小交角的双边估计。表中最后一列由总数减去小交角双点数得出。
- [`band_threshold`](../../SolitonClassification/Counting/BandThreshold.lean) 用[逐返回极限](../AngleLaw/README.zh.md)和子列提取证明统一估计。若存在违例，取越来越宽的上下界，仍可提取一列归一化正弦趋于有限正数的违例，得到矛盾。
- [`half_residue`](../../SolitonClassification/Counting/HalfResidue.lean) 用互素性把相反相位等价地识别为 $2k=N$。偶数时每个半波有一个这样的编号。奇数时没有。
- [`BandGrid.identified`](../../SolitonClassification/Counting/MiddleVisit.lean) 将相位判据换成真实交角。[`BandGrid.narrow_count`](../../SolitonClassification/Counting/NarrowPoints.lean) 只对选出的交点应用两次访问的计数公式。

当 $H=A^2$、$\varepsilon=A^{-2}$ 时，上式就是研究稿中相反相位的 $\varepsilon^{2/3}$ 量级。精确的极限系数见[交角极限](../AngleLaw/README.zh.md)。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Counting.NarrowCountAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1645 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Counting/NarrowCountAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Sheets.Counting` 中 497 个声明，其中 364 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
