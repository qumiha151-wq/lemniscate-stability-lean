# 任意连续标记测试的平方误差

[验收项 L2](../../../Completion.zh.md) · [原稿第五节](../LongChords/PhaseCoordinates.md) · [轨道平均](../MarkedLimit/README.zh.md) · [小集合估计](../MarkedConcentration/README.zh.md) · [Lean 结论](../../LengthGrowth/LongChords/MarkedSquare.lean)

`Marks.marked_square` 以同一条子列的 `Profile` 和 `Distribution` 为输入。对时空与标记上的连续实函数 $G$，以及非负连续钟时函数 $\chi$，只要 $\chi$ 在内部时段外为零，就有

$$
 \int \chi\,|f_j-G|^2\,d\Lambda_j
 \ \longrightarrow\
 \int \chi\,|F_*-G|^2\,d\Lambda .
$$

[`tested` 和 `target`](../../LengthGrowth/LongChords/MarkedErrors.lean) 分别写出两边的迭代积分。左边使用原流和原标记，右边使用密度 $\alpha g_*$ 和完整振子周期的均匀平均。`optimum` 是最优系数与法向量的配对，由 [`Layer.projection`](../../LengthGrowth/LongChords/OptimalVelocity.lean) 等于 $-\widehat X_t\cdot N$。

### 校验要点

- [`residual_integral`](../../LengthGrowth/LongChords/OrbitProjection.lean) 计算完整周期的二次矩。极限力与光滑法向测试 $Q$ 之间的平方误差正是投影代价减去该测试的得分。
- [`finite_compare` 和 `target_compare`](../../LengthGrowth/LongChords/MarkedErrors.lean) 给出两侧相同的平方误差比较。`margin_controls` 核实负测试功截断时保留的余量足以控制极限误差。
- [`envelope` 和 `target_int`](../../LengthGrowth/LongChords/MarkedEnvelope.lean) 通过可数个测试上界的下确界证明极限积分的可测性和可积性。
- `weak_proxy` 对连续函数 $\chi |Q-G|^2$ 使用已证的带标记弱收敛。`excess_ceiling` 在每个可测钟时子集上比较两个方向的差，随后由可数局部极小化消去投影余项。

原稿中的两个端点不在此结论的适用范围内。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.MarkedSquareAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 364 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/MarkedSquareAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 5331 个声明，其中 3841 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
