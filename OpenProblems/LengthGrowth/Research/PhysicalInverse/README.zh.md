# 截断轮廓在双端移动区间上的右逆

[`paired_inverse`](../../LengthGrowth/TwoEnds/PairedSolution.lean) 是[手稿式 (4)](../RotatingFront/AllTurning.md) 中右逆与输出估计的 Lean 表述。下文的算子是截断轮廓 $K$ 处的线性化，包含原点项。

## 结论

设轮廓满足 `Matching.Front`。任取 $\sigma>0$，可以选取

$$
0<\eta<\min(1/8,\sigma\omega/2)
$$

和常数 $N,C$。对每一对独立给定的 $l,m\ge N$，有同一个适用于所有实值输入 $g$ 的有界实线性映射 $S$。它给出两侧的加权解，满足

$$
(\partial_\tau-D\mathcal B(K))u=f,\qquad
\|u\|_X+\sup_{t\ge0}e^{\eta t}\|u(t)\|_{H^2}\le C'\|f\|_Y.
$$

Lean 取 $g=e^{\eta t}f$，逐侧以各阶导数的 $L^2$ 范数表述上式，乘积范数取最大值。`ArmEquality` 是代表函数几乎处处的完整等式。`Paired` 包含外端的一、三阶条件和中心的四个传递条件。零到二阶分量有连续 $L^2$ 代表，中心值与一阶导数在 $t=0$ 也匹配。初始迹由 $S$ 选定，尚未对初始迹施加两项闭合约束。

## 从参考方程到截断方程

- [提升到时间空间](../../LengthGrowth/TwoEnds/LoadDifference.lean)时，将前三个空间分量合在一起。由[空间算子估计](../OperatorEstimate/README.zh.md)，长度始终至少为 $R$ 时，算子差 $\Delta$ 满足 $\|\Delta\|\le K e^{-R/256}$。
- [右端项的符号](../../LengthGrowth/TwoEnds/TruncatedLaw.lean)来自恒等式 $\mathcal L u=\mathcal L_{\rm ref}u-\Delta u$。设 $S_0$ 为[参考右逆](../PairedInverse/README.zh.md)。令 $S=S_0(I-\Delta S_0)^{-1}$，[统一阈值](../../LengthGrowth/TwoEnds/UniformShift.lean)保证 $\|\Delta S_0\|\le1/2$。调整的是受迫项，因此无需重新证明边界条件。
- [实值性](../../LengthGrowth/TwoEnds/PhysicalLaw.lean)通过共轭与原点迹、区间积分的交换证明。实值输入下可以去掉方程两侧的实部投影。

这里证明了右逆给出的解的迹估计。式 (4) 中对一般场的独立迹估计范围更广。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.PhysicalInverseAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 904 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/PhysicalInverseAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 1416 个声明，其中 1046 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
