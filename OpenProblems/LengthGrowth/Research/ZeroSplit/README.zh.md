# 截断相位与弦段拆分

[原稿第 3 节](../LongChords/PhaseThroughZeros.md) · [截断函数](../../LengthGrowth/LongChords/ZeroCap.lean) · [变上限积分](../../LengthGrowth/LongChords/ZeroLeibniz.lean) · [弦段拆分](../../LengthGrowth/LongChords/ZeroSplit.lean)

把正则化参数 $\delta$ 看作第三个坐标。用 $r=\sqrt{u_1^2+u_2^2+\delta^2}$ 记增广向量的模，$\Phi(u)=G(r)$。`Cap.plus_bounds` 证明 $\Phi+D\Phi\cdot u\le H(r)$，`Cap.grad_est`、`Cap.linear_est` 给出一阶和二阶导数的衰减。

长度 $h$ 的弦在 $w$ 处分成两段，各自额外的坐标为 $\delta t$ 和 $\delta(h-t)$，两段统一除以 $h$。由三角不等式和 $H$ 的次可加性，分段代价之和控制横跨弦的代价。`Cap.weight_range` 证明平均差额在 $[0,4/k]$ 内，对每个正弦长都成立。

`Cap.drefund` 对一侧弦段的平均 $G$ 代价求导。乘以 $h$ 后得到端点代价减去相应的平均 $H$ 代价。`Cap.correction_cap` 将两侧的原函数和跨弦平均合并，绝对值至多为 $3/k$。这一步避免了用未平滑密度替换平滑密度时的误差。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroSplitAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 406 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroSplitAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 1213 个声明，其中 914 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
