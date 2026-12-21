# 非对称扰动的中心项与两个半轴解算子

[`profile_solvers`](../../LengthGrowth/TwoEnds/ProfileSolvers.lean) 对[一般转数构造](../RotatingFront/AllTurning.md)里的同一个定常剖面 $U$，给出中心奇分量、偶分量和平坦端的[共同时间权重](../EvenLines/README.zh.md)及加权解算子。`CenterPair.solvers` 适用于任意满足 `Matching.Front` 的剖面。对两类光滑输入，`CenterPair` 都给出原方程方向导数与算子输出几乎处处相等的证明。

## 式（1）和式（2）

[固定原点](../../LengthGrowth/TwoEnds/AnchoredPrimitive.lean)使 $G[k](0)=0$。对任意 $k\in C^2$、$v\in C^1$ 和实数 $s$，在紧区间上交换求导与积分并[分部积分](../../LengthGrowth/TwoEnds/SignedVariation.lean)，得到

$$
DG[k]v(s)=-k(s)v'(s)+k'(s)v(s)-k'(0)v(0)+k(0)v'(0)
 -2\int_0^s(k''+k^3)v.
$$

积分带方向，公式同时包含 $s<0$。再对[完整曲率方程](../../LengthGrowth/TwoEnds/AnchoredEquation.lean)求导。令 $k=U$，由 $U(0)=0$ 得到相对于单侧公式的额外项

$$
  -U'(s)U'(0)v(0).
$$

[空间通量](../../LengthGrowth/TwoEnds/SignedFlux.lean)满足 $G_s=1/2-kF$ 和 $\mathcal B=(-F_s+kG)_s$。在 $k_s=k_{sss}=0$ 的端点，通量与端点移动产生的项恰好抵消。

## 算子核对

- [中心取值](../../LengthGrowth/TwoEnds/EvenTrace.lean)由连续代表定义，满足 $|v(0)|\le\|v\|_2+\|v'\|_2$。乘上 $-U'(0)U'$ 得到[秩至多为一的算子](../../LengthGrowth/TwoEnds/TraceColumn.lean)。
- [三个局部乘子](../../LengthGrowth/TwoEnds/EvenTerms.lean)和[积分项](../../LengthGrowth/TwoEnds/EvenDefect.lean)连同中心项都紧、保持实值，并由至多二阶的范数控制。
- [光滑输入的嵌入](../../LengthGrowth/TwoEnds/EvenClassical.lean)保留原点取值。[`even_action` 和 `odd_action`](../../LengthGrowth/TwoEnds/EvenAction.lean)把两个算子与同一方向导数对应起来。奇分量的取值为零，偶分量保留完整修正。

这里的解算子分别作用于两个半轴分量。[整线传递条件和空间算子](../WholeLineDomain/README.zh.md)已验证。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.CenteredVariationAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 330 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/CenteredVariationAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 152 个声明，其中 118 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
