# 背景高度、斜率和质量的共同方程

[`Setup.input`](../../Migration/Carrier/Correction/BackgroundSystem.lean) 在每个时刻和角度给出修正公式的全部系数。它直接读取真实脉冲、两项余弦热解和奇热解，不再把各个导数当作独立的数据。

| Lean 结论 | 内容 |
| --- | --- |
| `value`、`turn_L` | 背景高度等于[已证简单的曲线](../PastEmbedding/README.zh.md)的高度，转弯处的总斜率为 $d(t)\cos q$ |
| `mass_pos` | $M=\sin^2 q+d(t)^2\cos^2 q$ 处处为正 |
| `w_q`、`L_q`、`w_t` | 三个慢热解之和满足 $w'=L$、$L'=L_q$ 和 $w_t=-L_q-w$ |
| `y_q`、`z_q`、`y_t` | 脉冲高度的两阶空间导数以及含 $E_p$ 的时间方程 |
| `current`、`I_q`、`mass_t` | 由[真实通量](../PulseIdentities/README.zh.md)同时得到中间方程和质量方程 |

时间恒等式均覆盖 $t=0$，其中脉冲的时间导数取左导数。

## 接续证明

[从修正方程返回式（2.1）](../ExactChart/README.zh.md)在闭半轴上合并全部项，还原原方程和连续商。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Correction.BackgroundSystemAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 117 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Correction/BackgroundSystemAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Correction` 中 305 个声明，其中 175 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
