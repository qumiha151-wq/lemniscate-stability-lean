# 拼接函数在移动区间上满足什么方程

这一节承接[双端联合校正](../CoupledWindows/README.zh.md)。两侧都用从中心向外的坐标 $x$。固定一侧，令 $L(t)=l+\omega\max(t,0)$，假设 $l\ge5$，$\omega\ge0$。

## 参考方程

记 $Y=(Y_0,\ldots,Y_4,Y_t)$ 为拼接后的加权场。$Y_t$ 是固定 $x$ 的时间导数乘以权重，故弱时间导数满足 $\partial_tY_0=Y_t+\eta Y_0$。以 $T$ 表示整线中心算子在这一侧的低阶部分，$\chi_L$ 为中心截断。[`side_reference`](../../LengthGrowth/TwoEnds/ArmReference.lean) 证明在 $0<x<L(t)$ 内几乎处处有

$$
\operatorname{Re}\left(Y_t+Y_4+\tfrac52Y_2+2Y_0+\omega Y_1-\chi_L T(Y_0,Y_1,Y_2)\right)=\operatorname{Re}g.
$$

这里 $T$ 的输入已经是拼接函数本身。关键是[局部性](../../LengthGrowth/TwoEnds/LocalTrace.lean)。在 $\chi_L$ 的支集上，零阶至二阶分量与中心解一致。原点迹由首个单位区间决定，Volterra 积分只用 $0$ 到 $x$ 之间的数据。这样就能消去方程中对区间外延拓的依赖。

## 正则性

- [空间代表](../../LengthGrowth/TwoEnds/ArmSpatial.lean)逐阶满足微积分基本定理，外端的一阶与三阶导数为零。中心的零阶至三阶迹全部保留，便于核对两侧传递条件。
- [弱时间导数](../../LengthGrowth/TwoEnds/ArmTime.lean)对一般的时空测试函数成立。反射项的移动速度贡献由一次空间分部积分处理。
- [连续迹](../../LengthGrowth/TwoEnds/ArmTrace.lean)在前三个空间分量的 $L^2$ 范数下连续，并有独立于区间长度的拼接估计。区间外按零延拓。
- [`SideWindows.regular`](../../LengthGrowth/TwoEnds/ArmRegular.lean)汇总实值性、逐时空间正则性、时间弱方程和支集。实值性证明包括[原点迹与积分项](../../LengthGrowth/TwoEnds/ArmReal.lean)。

参考方程的低阶部分为 $\chi_L T$。要得到[手稿式 (4)](../RotatingFront/AllTurning.md) 中截断轮廓的线性化算子，可用[空间算子比较](../OperatorEstimate/README.zh.md)和[时间上的校正](../PhysicalInverse/README.zh.md)。

## 接续证明

[参考右逆](../PairedInverse/README.zh.md)把两侧的正则性、中心传递条件与统一估计合并。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.ArmRegularityAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 439 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/ArmRegularityAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 856 个声明，其中 645 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
