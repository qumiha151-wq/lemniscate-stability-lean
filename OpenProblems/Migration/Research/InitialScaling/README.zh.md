# 快速起伏曲线的初始长度和弯曲能量

设 $Y$ 是固定的正则慢曲线，记 $Z=Y'$。平稳波的切向量、法向量、曲率和平均水平速度分别记为 $T_0,N_0,k_0,b$。对微观曲线 $X_n$ 定义宏观曲线

$$
 \widehat X_n(a)=\frac{X_n(na)}{nb},\qquad 0\le a\le 2\pi .
$$

若 $X_n$ 至少二次连续可微，且在整个参数区间上有一致估计

$$
 X_n'(na)=Z(a)T_0(na)+o(1),\qquad
 X_n''(na)=Z(a)\,k_0(na)N_0(na)+o(1),
$$

则 [`Repeat.Match.both`](../../Migration/Carrier/EnergyAsymptotic.lean) 证明

$$
 L(\widehat X_n)\longrightarrow L(Y)/b,\qquad
 \frac{E(\widehat X_n)}{n^2}\longrightarrow
 \frac b2\langle k_0^2\rangle \int_0^{2\pi}\frac{da}{|Z(a)|}>0 .
$$

因此能量趋于无穷。单独的[长度结论](../../Migration/Carrier/DerivativeErrors.lean)只需要一阶估计。若误差有界于 $C/n$，则满足所需的趋零条件。这里的假设是对给定曲线的一致估计，长时间演化中这些估计的来源另需证明。

## 直接核验能量系数

给定速度 $v$ 与二阶导数 $w$，二倍弯曲能量密度为

$$
 H(v,w)=\frac{\operatorname{Im}(\overline v w)^2}{|v|^5}.
$$

[链式法则](../../Migration/Carrier/GeometryScaling.lean)给出精确的缩放因子 $n^2b$。[平稳波的导数对](../../Migration/Carrier/BendingDensity.lean)代入后得到 $H=k_0^2/|Z|$。这些导数对的取值落在固定的[紧集](../../Migration/Carrier/ProfileRange.lean)内，且第一分量与零保持正距离。故替换成实际导数不会改变缩放后的极限。

[平均公式](../../Migration/Carrier/CellMean.lean)适用于任意连续的慢权重和连续的周期快变量。把区间分成 $n$ 个等长小段。减去周期均值后，每段与常数权重的积分为零。将权重替换成它在左端点的值，误差由长度 $2\pi/n$ 上的振幅控制。这给出[有限频率下的误差上界](../../Migration/Carrier/OscillationAverage.lean)。

## 接续证明

[长度倍数与共同分隔线](../GapTransfer/README.zh.md)把初末两端的估计转化为相对于初始长度的严格间隔。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.InitialScalingAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 125 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/InitialScalingAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier` 中 1329 个声明，其中 1023 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
