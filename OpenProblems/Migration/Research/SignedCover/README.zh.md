# 方向、遍历次数和指定长度

[`Degree.prescribe`](../../Migration/Carrier/PrescribedTurn.lean)是第 13 节的转数推论。给定非零整数 $n$、长度 $L>0$ 和目标倍数 $B\ge0$，假定有一个初始嵌入的自由流严格例子，对应目标倍数 $B|n|$。则有一个自由流满足

- 初始长度恰为 $L$，在每个时刻转数都等于 $n$。
- 初始曲线在水平轴上方，观察时刻的曲线在 $y=-BL$ 下方，投影间隔严格大于 $BL$。
- 初始曲线无自交当且仅当 $|n|=1$。多重遍历时，嵌入性按参数化来判断。

## 转数与速度方程

由[切线转数定理](../Turning/README.zh.md)可知，原初始曲线转数为 $\pm1$。[正则同伦不变性](../../Migration/Carrier/TurnHomotopy.lean)只用速度的联合连续性、非消失性与闭合性，后来发生自交也适用。

取 $m=n$ 或 $m=-n$，令 $X_m(x)=X(mx)$。[实值角增量](../../Migration/Carrier/SignedLap.lean)乘以 $m$，因而可[选择所需方向](../../Migration/Carrier/ChooseOrientation.lean)。记 $\epsilon=m/|m|$。[弧长导数和法向量](../../Migration/Carrier/LapGeometry.lean)各乘以 $\epsilon$，[曲率与弹性力](../../Migration/Carrier/LapForce.lean)也各乘以 $\epsilon$。符号在法向速度向量中抵消，所以[时间与演化方程](../../Migration/Carrier/LapEvolution.lean)都保持不变。

## 长度为什么要预先调整

[长度](../../Migration/Carrier/LapLength.lean)和[弯曲能](../../Migration/Carrier/LapEnergy.lean)各乘以 $|m|$，两片的像集和间隔不变。先把原例子的总长定为 $L/|n|$ 再遍历 $|n|$ 次，即得结论。这里仍需给出达到相应倍数的嵌入自由流。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SignedCoverAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 172 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SignedCoverAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Degree` 中 93 个声明，其中 80 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
