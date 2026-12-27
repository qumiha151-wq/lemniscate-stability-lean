# 相位原函数与速度估计

[验收项 L2](../../../Completion.zh.md) · [原稿第四节](../LongChords/PhaseCoordinates.md) · [局部守恒](../PhaseTranslation/README.zh.md)

把相位密度的空间原函数记作 $B(y,s)=\int_0^y n(x,s)\,dx$，把总通量 $qn+J$ 的空间平均记作 $v(s)$。取
$$
 A(y,s)=B(y,s)-\int_0^1 B(x,s)\,dx+\int_0^s v(u)\,du .
$$
这组选取把提升的平移固定下来。下限固定在零，局部守恒只在物理时间内部使用。

- [`position_deriv`、`potential_jump`、`potential_motion`](../../LengthGrowth/LongChords/PhasePotential.lean) 分别验证 $A_y=n$、周期增量为 $P$、$A_s=qn+J$ 的空间测试形式。对任意连续周期函数 $f$，使用 $\phi(y)=y\int f-\int_0^y f$ 来测试局部守恒，空间平均项恰好补回常数分量。
- [`rms_pair` 和 `rms_product`](../../LengthGrowth/LongChords/WeakNorm.lean) 给出空间平方范数的配对估计。代码中 `rms` 表示平方积分的平方根。
- [`current_bound` 和 `density_bound`](../../LengthGrowth/LongChords/PhaseVelocityBounds.lean) 给出 $J$ 的平方积分界与 $n$ 的逐点上界。停钟切片只使用 $n\ge0$，允许相位坐标在空间上有平坦区间。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.PhaseVelocityBoundsAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 332 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/PhaseVelocityBoundsAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 4569 个声明，其中 3312 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
