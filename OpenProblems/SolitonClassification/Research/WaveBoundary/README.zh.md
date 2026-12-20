# 相反相位的纵向系数

在一个零点起始的半波上，用 $s\in[0,1]$ 计时，$C$ 为半波长度。记振子为 $U$，$u=U^2/2$，$v$ 为对原振子时间的导数，$\vartheta$ 为相对切向角。

[`boundary_gap`](../../SolitonClassification/Sheets/LongitudinalPrimitive.lean) 将两种半波的纵向速度修正之差积分，除以二后的系数为

$$c_0=\frac{\pi y\,v(0)}{3w\sqrt{w}}.$$

这里采用归一化位置的纵向分量。若再乘以 $\sqrt{w}$，就得到文稿的 $\pm\pi y/(3w)$。[`model_nonzero`](../../SolitonClassification/Sheets/CoefficientSign.lean) 证明系数在整个非退化极限椭圆上非零，圆也包括在内。原因是 $wy=-\sigma Dt$，而起点处 $v(0)=\pm1$。

## 端点计算

1. [`wave_heading_d`](../../SolitonClassification/Sheets/WaveHeading.lean) 通过单位切向量和实数角度提升求导，覆盖反正弦的两个端点。[`Zero.turn`](../../SolitonClassification/Sheets/HalfHeading.lean) 给出半波的有符号转角。
2. 取[应力的差与角度的和](../../SolitonClassification/Sheets/HalfParity.lean)，消去含 $x$ 的项。[`speed_gap`](../../SolitonClassification/Sheets/LongitudinalForce.lean) 只剩下同一振子的函数。
3. 原函数中的振子部分为 $\vartheta+uv-CsU$。在半波两端 $U=u=0$，只有角度差留下。

这里验证参考方程的系数。该系数与实际位置差极限的对应需要对短时间轨道求导。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Sheets.WaveBoundaryAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1496 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Sheets/WaveBoundaryAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Sheets` 中 355 个声明，其中 242 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
