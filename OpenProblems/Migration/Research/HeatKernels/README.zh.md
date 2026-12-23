# 两个周期逆在真实厚度曲线上的时间核

[`both_kernels`](../../Migration/Carrier/TimeSynthesis/HeatKernels.lean) 把[所有七个归一化输出](../NormalizedSymbol/README.zh.md)逐一接入[频移核估计](../ShiftKernelDecay/README.zh.md)。定理同时覆盖使用全部数据的解和使用[低频简化数据](../ReducedPair/README.zh.md)的解。

## 结论中的三个部分

固定输入频率和角度，并任选七个分量之一，写 $F(d)$ 为该分量。其时间轨迹由两项组成
$$
 F(d(t))=F(d_\infty)+\frac{1}{2\pi}
   \int_{\mathbb R}e^{it\zeta}\widehat{F(d)-F(d_\infty)}(\zeta)\,d\zeta .
$$
Lean 同时给出常数项的上界、频移核的两种衰减界和对所有时刻成立的还原等式。两种解共用同一套上界，系数与所选角度和输入频率无关。

## 一致性

在 $n^{-1.01}\le d\le n^{-0.77}$ 上，零阶估计由最小厚度处的值 $L_*$ 控制，求导的阶乘估计取统一底数 $16L_*+18$。$L_*$ 至多为常数乘以 $1+\log n$。沿热方程生成的厚度曲线使用 $n^{0.47}$ 的时间导数尺度。这里仍固定一个输入频率，下一步是对输入频率积分。

## 接续证明

[频移矩的明确导数阶数](../WeightedShift/README.zh.md)给出导数阶数的充分条件和一阶频移矩的绝对积分估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeSynthesis.HeatKernelsAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 157 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeSynthesis/HeatKernelsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeSynthesis` 中 228 个声明，其中 131 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
