# 两种厚度之间的统一误差

[`uniform`](../../Migration/Carrier/MovingDensity/ThicknessComparison.lean) 在[公共主项](../CommonMass/README.zh.md)的条件下，设两个厚度均在 $(0,D]$，其中 $D\le1/200000000$。共同的频率参数为 $\mu=\sqrt{1+|\xi|}$，两组数据在各自原始权重下的上界均为 $K$。记 $H=Mb+2dc z$。则在整个圆上
$$
 |H_2-H_1|\le 4D\,C_D K,\qquad
 |I_2-I_1|\le4\mu^2D\,C_D K,\qquad
 C_D=213820\,C_{\rm height}(1+\log(3/D)).
$$

## 为什么无需最小厚度

固定厚度估计已经控制 $|z(0)|+d|a|$，也控制每点的 $|y|+|z|$。所以一次余项只需在原点及当前角度各用一次原估计，不发生除以小厚度。最后用 $d(1+\log(3/d))$ 在此范围单调递增，将两个上界同时替换为最大厚度的上界。

比较要求频率、$P$ 以及 $dcG+J$ 一致。特别是 $G=0$ 的低频质量子问题，可以直接比较两个正厚度解，不依赖两者比值。

## 接续证明

[低频差估计的幂次余量](../LowBand/README.zh.md)给出任意对数损失后仍然有效的低频比较，覆盖固定倍数扩大的窗口。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingDensity.ThicknessComparisonAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 26 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingDensity/ThicknessComparisonAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MovingDensity` 中 40 个声明，其中 29 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
