# 从可能停走的钟回到物理时间

[验收项 L2](../../../Completion.zh.md) · [原稿第四节末尾](../LongChords/PhaseCoordinates.md) · [钟时方程](../ClockedPhase/README.zh.md) · [物理时间入口](../../LengthGrowth/LongChords/PhaseRealization.lean)

记 $\tau$ 为单调非减的物理时间，$s$ 为钟时。选定任意单调右逆 $\rho$，令 $\widehat X(t)=\widetilde X(\rho(t))$。

### 为什么与右逆的选择无关

[`ClockPosition.clock_motion`](../../LengthGrowth/LongChords/ClockDisplacement.lean) 对任一分量和内部钟时 $s_1\le s_2$ 给出

$$
\|\widetilde X(s_2)-\widetilde X(s_1)\|_{L^2}^2
\le H(s_2-s_1)(\tau(s_2)-\tau(s_1)).
$$

证明先对固定的周期测试应用标量积分不等式，再用可数稠密测试取回整个平方范数。[`ClockPosition.fibre`](../../LengthGrowth/LongChords/StoppedFibres.lean) 借助空间连续性，把停钟时的 $L^2$ 相等提升为处处相等。紧性还给出 $\widehat X$ 的逐点时间连续性。

### 为什么允许右逆跳跃

- [`Selection.push`](../../LengthGrowth/LongChords/ClockDisplacement.lean) 用半直线的测度证明 $\rho$ 把 $dt$ 推到 $\tau'(s)\,ds$。`Selection.inverse_rule` 得到 $\tau'(\rho(t))\rho'(t)=1$ 几乎处处。
- `Selection.variation` 对不交区间的右逆增量求和，结果至多为 $1$。配合位移的乘积上界，`ClockPosition.absolute` 证明所有平方可积空间测试下的积分在物理时间上绝对连续。
- [`ClockPosition.weak`](../../LengthGrowth/LongChords/PhysicalObservations.lean) 在同一个满测集上同时得到所有这些测试的导数。可积函数 $1+H\rho'$ 控制速度平方、二阶空间导数和能量测试。
- `ClockedPhase.realize` 在任意内部非退化紧区间构造 `Motion`、`Regular`、`Annulus` 和两组 `Admissible`。至此可以对实际极限曲线应用[能量和长度恒等式](../../LengthGrowth/LongChords/PhaseContinuity.lean)。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.PhaseRealizationAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 351 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/PhaseRealizationAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 5040 个声明，其中 3646 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
