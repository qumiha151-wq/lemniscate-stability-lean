# 展开角方程和单周期传递算子的范数

[目录](../LongChords/README.zh.md) · [前一组估计](../DevelopmentLoss/README.zh.md) · [原稿](../LongChords/ChordLoss.md) · [角度方程](../../LengthGrowth/LongChords/DevelopmentEquation.lean) · [传递算子](../../LengthGrowth/LongChords/TransferMinimum.lean)

## 哪些选择给出相同的判据

对正尺度 $r$，`Test.solve` 给出 $\delta_s=k-\sin(\delta)/r$ 在任意接缝、任意实初值下的唯一全局解。先在任意长的有界区间解方程，再用唯一性拼接。

在法向自由弹性流的每个 $t\ge1$ 取 $r=t^{1/4}$。下列每个条件都等价于 $L(t)=O(t^{1/4})$。

| 展开损失 $B=r^{-1}\int_a^{a+L}(1-\cos\delta)\,ds$ 的条件 | `Trajectory` 中的定理 |
| --- | --- |
| 每个时刻能选到一个解和接缝，界与时间无关 | `development_criterion` |
| 所有解和接缝共用一个界 | `uniform_criterion` |
| 每个时刻先对解与接缝取下确界，所得函数有上界 | `infimum_criterion` |

最后一项允许取下确界加任意固定的正误差。证明中取 $1$。

## 固定接缝时的最小值

把平面视为实向量空间 $\mathbb C$，单位切向量为 $T$。`Test.fundamental` 构造实线性基本解 $P$，使得 $P(a)=I$ 且 $Z(s)=P(s)z$ 满足 $Z_s=T\overline Z/(2r)$。这是原稿的二阶矩阵系统。

取切向角的实提升 $\theta$。每个角解给出
$$
 Z(s)=\exp\left(\frac1{2r}\int_a^s \cos\delta\,du
            +\frac i2(\theta(s)-\delta(s))\right).
$$
初向量遍历单位圆，且 $B=L/r-2\log|Z(a+L)|$。单位圆紧，算子范数能取到，`Test.Fundamental.minimum` 因而证明
$$
\min_{\delta(a)} B=\frac Lr-2\log\|P(a+L)\|_{\rm op}.
$$
此处接缝固定。前面的时间判据还允许接缝随时间改变。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.TransferMinimumAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 169 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/TransferMinimumAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 174 个声明，其中 137 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
