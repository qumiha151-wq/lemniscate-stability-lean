# 高频段的高度和完整质量

[`Lines.high_sweep` 和 `Lines.high_errors`](../../Migration/Carrier/TimeSynthesis/HighOutputs.lean) 对[实际空间解](../FieldSynthesis/README.zh.md)的两个特定量给出频谱及频移矩估计。输入为五项数据，振幅取 $K E_k(\eta)$，在 $|\eta|<n^{0.74}$ 时为零。频谱可以在过渡区连续地截断。

## 保留高度的额外衰减

直接估计 $y$，在所有输出频率上保留 $E_k/\mu$。第二个量为

$$
 \frac{H}{R_+}=\frac{M b+2d\cos(q)z+P}{|\sin q|+n^{-0.77}} .
$$

分母与时间无关，分子中的 $P$ 包含随时间变化的输入权重。由[固定上半径估计](../FullMassBounds/README.zh.md)，它的输出密度保持 $E_k$ 界。两者的逆变换都是逐时刻的等式。

## 时间变化带来的两项

记 $\omega(\xi)=1/2+i\xi$。将 [频移积分](../TransferEstimates/README.zh.md) 中的核乘 $i(\xi-\eta)$，所得频谱记为 $C_1$。在 $J\ge k+55$ 时，

$$
 |C_1(y)| \le C_y \mu E_k,\qquad
 |C_1(H/R_+)/\omega|\le C_H E_k.
$$

`heightCost` 与 `massCost` 明列常数，都含有 $n^{0.48}/n^{0.74}$。这里质量仍按 $R_+$ 归一化，换回实际 $R$ 需要另一次乘法估计。

## 接续证明

[时间微分与质量修正](../ShiftedTime/README.zh.md)用输入、输出频率之差证明时间微分公式，并在质量中精确消去厚度变化项。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeSynthesis.HighOutputsAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 163 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeSynthesis/HighOutputsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeSynthesis` 中 454 个声明，其中 302 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
