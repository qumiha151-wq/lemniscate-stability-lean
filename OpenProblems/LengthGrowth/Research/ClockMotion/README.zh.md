# 同一损失下的位置演化

[验收项 L1](../../../Completion.zh.md) · [原稿式 (11)](../LongChords/MacroscopicPhase.md) · [局部耗散](../SharpDissipation/README.zh.md) · [Lean 定理](../../LengthGrowth/LongChords/ClockMotion.lean)

`Equation.motion` 在极限曲线的两个坐标上给出下列等式。对于一个坐标 $X$ 及对应的应力分量 $W$，任意周期 $C^1$ 测试 $\varphi$ 和每个 $s\in[0,1]$ 都满足
$$
\int_0^1\varphi(y)(X(s,y)-X(0,y))\,dy
 =\int_0^s\left(\frac{\nu_t(Q_t)}{m(t)}
 -\frac{3b\alpha(t)}{m(t)}\int_0^1\varphi S\,\partial_y W\,dy\right)dt .
$$
两项分别可积。$Q_t$ 是下式扣除其空间均值后的函数
$$
 \int_0^y\varphi'(z)X(t,z)\,dz
 -y\int_0^1\varphi'(z)X(t,z)\,dz-\varphi(y)X(t,y).
$$
这是用损失泛函表达的输运弱形式。由 $q_y=(\nu_t-\nu_t(1)\,dy)/m$ 以及 $q$ 的零均值规范，$\int\varphi qX_y=\nu_t(Q_t)/m$。Lean 直接从[有限频率输运恒等式](../../LengthGrowth/LongChords/CenteredTransport.lean)得到这一配对，避免选择 $q$ 在跳跃点的值。停钟时只保留输运部分。

## 证明的衔接

- [`PositionTests`](../../LengthGrowth/LongChords/PositionTests.lean) 证明 $X\mapsto Q$ 在连续函数空间中连续，并给出测试的一致界。
- [`MovingLoss`](../../LengthGrowth/LongChords/MovingLoss.lean) 先令测试依赖时刻再取极限，使用与式 (10) 相同的 $\nu_t$，并加入[已验证的力项](../EffectiveForce/README.zh.md)。
- [`ClockMotion`](../../LengthGrowth/LongChords/ClockMotion.lean) 将时钟积分换成物理时间积分，在实际曲线上作矩形积分，再由位置的一致收敛识别每一时刻的增量。

输入 `Profile` 和 `Distribution` 分别见[实际流的子列](../ActivePhase/README.zh.md)与[损失泛函的抽取](../SimultaneousTests/README.zh.md)。本页结论为式 (11) 的弱形式。其后相位的链式法则另行核验。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ClockMotionAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 293 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ClockMotionAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 3643 个声明，其中 2568 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
