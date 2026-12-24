# 非线性嵌入图与终点公式

[`localized_chart`](../../Migration/Carrier/ProfileConstruction/ActualChart.lean) 从第一象限内任意一个闭区间 `[c−w,c+w]` 和 `0<κ≤1/10000` 出发。要求 `w>0`。它给出一个支集落在该区间、中心振幅为一的包络和相应脉冲。这个脉冲对所有充分大的偶数 `n` 通用。

## 定理保证什么

- [`Fields.Admissible`](../../Migration/Carrier/Correction/ChartPositivity.lean) 给出过去闭半轴上的原方程以及质量、伸缩率、度量的正性。
- 对每个 `t≤0`，曲线 `(cos q,y(t,q))` 是正则的，在一个半开周期上单射。两支的高度差至少是 `e sin q`，其中 `0<q<π`，`e=n^(-1−7κ/2)`。
- [`Target`](../../Migration/Carrier/Correction/TerminalTarget.lean) 给出终点的六项分解、常数位移的严格上下界和转点斜率。令 `λ=n^(−κ)`。余项 `G` 满足 `‖G‖∞+‖G′‖∞≤e λ^(1/8)` 及 `‖G″‖∞≤λ^(1/8)`。

## 证明如何衔接

`profiles` 写出 [快脉冲](../PulseExtension/README.zh.md)、[偶频热解](../EvenProfiles/README.zh.md) 和 [奇频热解](../OddProfiles/README.zh.md) 组成的十六项背景。`match_profiles` 逐点恢复过去半轴上的实际输入。`profile_bounds` 和 `end_estimate` 验证[修正定理](../PhysicalChart/README.zh.md)所用的全部背景估计。

`terminal_chart` 保留 Fourier 解和任意给定的有限阶参数 `k≥2`、`J≥k+55`。`terminal_fields` 取 `k=2`、`J=57`，仅保留图方程、正性、嵌入性和终点估计。`localized_chart` 再构造脉冲。

这一步没有断言同一个图解具有任意阶内点正则性，也没有断言后续自由弹性流已经越过收缩点。

## 接续证明

[修正解的时间导数与联合连续性](../TemporalJets/README.zh.md)证明七个分量至 k−2 阶的时间导数与空间变量联合连续。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.ProfileConstruction.ActualChartAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 215 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/ProfileConstruction/ActualChartAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.ProfileConstruction` 中 187 个声明，其中 145 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
