# 从角度修正到原参数的普通弹性流

[`reference_from_solution`](../../Migration/Carrier/MaterialPhase/OrdinaryPassage.lean) 以文稿第 7 节使用的角度和长度单位给出普通弹性流。对充分大的偶数 $n$，在前述 `Solution` 条件下，每个充分接近零的负时刻 $\tau$ 都有实际轨道 $Z$，满足
$$
 Z(0,q)=n(\cos q+i\,y(\tau,q)).
$$
同一切片的高度保留[完整终端估计](../InteriorSwitch/README.zh.md)。

## 参数和时间

从[收缩历史](../CorrectedHistory/README.zh.md)的材料参数出发，用角度逆映射的满射性、正导数及整周期平移律恢复原角度。然后对普通流 $W$ 做
$$
 Z(S,q)=n W(S/n^4,q).
$$
`scaled_forward` 验证法向速度和弯曲力同乘 $n^{-3}$。这个变换允许参考流有切向速度，保留了对所有非负时间的演化结论。

## 和切换定理的关系

`Passage` 说明若某个 $S>0$ 满足每点 $\operatorname{Im} Z(S,q)>0$，则由紧性得到严格正的最小高度，进而在 $S/n^4$ 取得[单次切换定理](../SingleSwitch/README.zh.md)的 `Switch`。同一切换适用于任意目标间距和指定初始长度。

仍需构造满足 `Solution` 的非线性修正，并证明上述全曲线正高度。此处没有把两项条件当成已成立的事实。

## 接续证明

[从任意正厚度解直接提取公共质量主项](../CommonMass/README.zh.md)从任意正厚度解抽取零厚度系统，质量与通量的剩余项均精确含有厚度因子。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MaterialPhase.OrdinaryPassageAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1450 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MaterialPhase/OrdinaryPassageAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MaterialPhase` 中 356 个声明，其中 271 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
