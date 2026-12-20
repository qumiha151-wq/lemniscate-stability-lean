# 两次半波的局部比较

[二阶中点公式](../HalfWave/README.zh.md)把长时间返回的修正表示为整波的一阶变化。下面将这项修正消掉，把剩余误差归结为从同一点出发的两次短时间演化。

## 抵消公式

设 $J,K$ 表示连续的两个半波，它们的一阶速度相同，记为 $v$，一阶速度的微分为 $L$。整波为 $KJ$。设 $y$ 为满足中点公式的样本，即

$$c^2\big(KJx-2y+x\big)\longrightarrow Lv.$$

由于 $c^2((KJx-Jx)-(Kx-x))\to Lv$，两式相减即得

$$c^2\left(Jx-y-\tfrac12(Jx-Kx)\right)\longrightarrow 0.$$

[`cancel_projected`](../../SolitonClassification/Cycles/HalfCancellation.lean) 允许只计算需要的线性投影。[`opposite_offset`](../../SolitonClassification/Cycles/OppositeOffset.lean) 进一步把 $c^2(Jx-y)$ 的极限写成两个局部响应之差的一半。

## 怎样得到局部响应

设 $T=1/c$。令轨道等于 $x+T u$，直接求解 $u$ 的方程。$T=0$ 时，右端沿固定状态取样，可以直接积分。

- [`local_step`](../../SolitonClassification/Cycles/SmoothDisplacement.lean) 证明除过时间的位移在零时间附近依然光滑。[`Gives.endpoint`](../../SolitonClassification/Cycles/PhysicalStep.lean) 把它还原为原方程的终点。
- [`LocalStep.pulse`](../../SolitonClassification/Cycles/MotionPulse.lean) 推出速度和一阶变化率。[`response_diff`](../../SolitonClassification/Cycles/ResponseDifference.lean) 要求两种位移在时间与小参数同时为零时对附近状态和其余参数一致。其余参数只需收敛，毋须指定收敛速度。

本页验证的是局部比较方法。实际自交计数还需要核对具体曲线的条件、计算投影并计数。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Cycles.TwoLaunchesAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1450 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Cycles/TwoLaunchesAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete` 中 182 个声明，其中 121 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
