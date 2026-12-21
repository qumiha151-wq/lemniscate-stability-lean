# 不等长移动区间上的参考右逆

[`reference_inverse`](../../LengthGrowth/TwoEnds/ReferenceInverse.lean) 将[中心求解](../CentralEvolution/README.zh.md)、[联合误差校正](../CoupledWindows/README.zh.md)和[拼接后的方程](../ArmRegularity/README.zh.md)合并为一个定理。

## 量词

给定满足 `Matching.Front` 的轮廓及其低阶算子 `ArmModel`，对任意 $\varepsilon>0$，存在 $0<\eta<\min(\varepsilon,1/8)$ 和常数 $N,C$。任取 $l,m\ge N$，都存在一个有界实线性算子 $S$。它接受两侧独立的受迫项 $g=(g_+,g_-)$，输出两侧的加权场。$N,C$ 的选择先于 $l,m$，无需限制两者之比。`ArmModel` 的[存在性](../../LengthGrowth/TwoEnds/ArmModel.lean)已由同一轮廓条件推出。

## 对输出的保证

1. [`recover_loads`](../../LengthGrowth/TwoEnds/MovingInverse.lean) 对任意 $g$ 同时恢复两侧参考方程中的实部数据。每一侧满足外端的一阶和三阶齐次条件。
2. [`pair_meet`](../../LengthGrowth/TwoEnds/PairOutputs.lean) 证明几乎每一时刻，中心两侧的零、二阶迹相等，一、三阶迹互为相反数。负侧使用向外坐标，因此换回同一坐标后四个迹相等。
3. [`MovingInverse.traces`](../../LengthGrowth/TwoEnds/MovingInverse.lean) 给出零至二阶空间分量的连续 $L^2$ 路径。由[连续延拓](../../LengthGrowth/TwoEnds/MovingMatch.lean)，中心值及一阶导数对每个 $t\ge0$ 匹配，包含 $t=0$。初始数据由求解算子选取。

每侧、每阶 $0\le i\le4$ 和每个 $t\ge0$ 均满足

$$
\|Y_i\|_{L^2_{t,x}}+\|Y_t\|_{L^2_{t,x}}+\|U(t)\|_{(L^2_x)^3}
\le C\max(\|g_+\|_{L^2_{t,x}},\|g_-\|_{L^2_{t,x}}).
$$

这里 $Y_t$ 表示加权后的物理时间导数，$U$ 是前三个分量的连续代表。上式是右逆输出的估计。[截断轮廓的线性化右逆](../PhysicalInverse/README.zh.md)沿用了这条估计。一般场的迹估计需单独论证。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.PairedInverseAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 447 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/PairedInverseAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 1002 个声明，其中 753 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
