# 两个偶热解的平均值和一半增益

[`Regular.pair_terminal`](../../Migration/Carrier/EvenHeat/HalfGain.lean) 对任意光滑、周期为 $\pi$ 的实偶函数 $k$ 证明
$$
 \frac{k(q)}n+b_1(0,q)+b_2(0,q)
 =\left(\frac{\langle k\rangle}{2n}-\langle l\rangle\right)+\frac{k(q)}{2n}+l(q).
$$
这里 $l$ 是[两端的具体抬升](../LiftEstimates/README.zh.md)，角括号为整圆平均。两个热解都由同一个[余弦级数](../EvenTurns/README.zh.md)构造，输入分别为 $-k/(2n)$ 和 $l$。零频项从级数中省去，因此终值分别为 $(\langle k\rangle-k)/(2n)$ 和 $l-\langle l\rangle$。

## 任意时刻都没有常数项

`mean_full` 把半周期平均转为整圆平均。`Regular.cancel` 用可求和的上界把积分移入级数，每个非零余弦模态的积分都为零。`Regular.no_mean` 由此得到两项各自的整圆平均为零，对全实轴上的反射延拓也成立。

## 第一项需要多少空间正则性

`Regular.spread` 只需在一个周期上控制 $k$ 的第 $2K+4$ 阶导数。若其绝对值至多为 $B|\lambda|^3$，则 $b_1$ 的高度、前两阶导数和除以 $\sin q$ 后的连续斜率均有 $C_{J,K}B|\lambda|^3/n$ 的时间傅里叶界。

## 接续证明

[真实脉冲的两项热修正和切换常数](../PulseBalance/README.zh.md)将真实脉冲的五阶余项代入，完成式（4.10）并算出常数项的显式误差。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.EvenHeat.HalfGainAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 38 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/EvenHeat/HalfGainAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.EvenHeat` 中 396 个声明，其中 314 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
