# 右侧校正函数的空间导数与中心迹

[`Closing.pulse_rows`](../../LengthGrowth/TwoEnds/PulseRows.lean) 将[联合系统](../ClosureSystem/README.zh.md)中的两个系数变成五个加权空间分量，分别对应零至四阶导数。这五个分量构成从 $\mathbb R^2$ 到时空 $L^2$ 的有界实线性映射。

## 空间支撑和拼接

令 $L(t)=l+\omega t$，$t\ge0$。两个校正函数依赖于 $L(t)-x$，其支撑包含在 $l/4\le L(t)-x\le l/2$ 内。于是每个空间导数在 $x\le L(t)/4$ 和 $x\ge L(t)$ 都为零。

- [`PulseRows.origin`](../../LengthGrowth/TwoEnds/PulseCenter.lean) 从半直线上的等价类恢复中心处的零至三阶迹，并证明它们全为零。
- [`PulseRows.spatial`](../../LengthGrowth/TwoEnds/PulseSections.lean) 给出连续代表、逐阶积分恒等式和移动端点处一阶、三阶导数为零的条件。
- [`PulseRows.isolated`](../../LengthGrowth/TwoEnds/PulseIsolation.lean) 处理参考方程的非局部部分。截断系数只可能在 $x<L(t)/5$ 非零，该处的积分和中心迹只读取已经为零的区间。因此整个局部化扰动项为零。

## 长度与时间估计

设 $v_z$ 是系数 $z$ 对应的校正函数，$0<\eta<1/8$。对每个 $0\le i\le4$，[加权切片估计](../../LengthGrowth/TwoEnds/WaveHeight.lean)为

$$
\|e^{\eta t}\partial_x^i v_z(t)\|_{L^2_x}
\le (M+(2+D)N)\,\frac{|z|}{\sqrt l}\, e^{-(1/8-\eta)t}.
$$

[连续切片](../../LengthGrowth/TwoEnds/WaveCurves.lean)在每个时刻都有定义，因而既能取初值，也能在 $t\ge0$ 上积分得到时空范数。这里的 $D,M,N$ 与联合系统相同。

## 接续证明

[时间导数与校正方程](../ControlLaw/README.zh.md)给出完整的右端校正映射。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.ControlFieldsAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 936 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/ControlFieldsAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 1780 个声明，其中 1263 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
