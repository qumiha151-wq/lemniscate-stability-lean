# 在同一时刻测试弦的变化

[验收项 L1](../../../Completion.zh.md) · [原稿第六节](../LongChords/MacroscopicPhase.md) · [位置方程](../ClockMotion/README.zh.md) · [时间求导](../../LengthGrowth/LongChords/SimultaneousMotion.lean)

对极限位置的任一坐标，`Balance.trace` 把已验证的时间积分等式与速度配对的统一估计结合。`Trace.simultaneous` 证明，除同一个零测时间集外，任意连续周期测试函数都能给出该时刻的位置积分导数。`Trace.vary` 还允许测试函数随相邻时刻一致收敛。

## 为何需要同一例外集

若 $X$ 是位置的一个分量，$\psi_t$ 是用时刻 $s,t$ 的弦构造的测试函数，求导中要处理
$$
\frac{\int_0^1\psi_t(y)\,(X(t,y)-X(s,y))\,dy}{t-s}.
$$
先对每个固定光滑测试取时间导数，会留下依赖于该测试的例外集。此处先用时间增量的统一界控制近似误差，再对可数稠密族选取共同的时刻，最后允许 $\psi_t$ 依赖于具体的弦。

## 控制估计

- [`PeriodicPosition`](../../LengthGrowth/LongChords/PeriodicPosition.lean) 延拓到实直线，核对接缝、空间 Lipschitz 界及一个周期上的导数。
- [`TransportAction`](../../LengthGrowth/LongChords/TransportAction.lean) 对 $F=\psi X_y$ 用 $y\int_0^1 F-\int_0^y F$ 作为原函数。与扣除常数部分的损失配对，得到由 $\int |F|$ 控制的输运项。
- [`ForceEstimates`](../../LengthGrowth/LongChords/ForceEstimates.lean) 从式 (10) 推出 $\alpha\int|W_y|^2$ 和 $\alpha\int|3 W_y/g_*|^2$ 的一致上界。停钟时的力项按零处理。
- [`ClockAction`](../../LengthGrowth/LongChords/ClockAction.lean) 控制速度在连续测试上的作用。[`SimultaneousMotion`](../../LengthGrowth/LongChords/SimultaneousMotion.lean) 由此得到上面的差商极限。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.SimultaneousMotionAudit`。本组 6 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 298 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/SimultaneousMotionAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 3782 个声明，其中 2669 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
