# 时变三行方程的精确右逆

## 结论

[`moving_right_inverse`](../../Migration/Carrier/MovingSolver/ExactRightInverse.lean) 证明第 3 节的线性求解步骤。固定 `k ≥ 2`、`J ≥ k + 55` 和厚度控制常数。对充分大的 `N` 以及满足 `SlowHeat.Parameters.Control` 的实际厚度 `d(t)`，存在从五分量输入空间到十一分量解空间的有界复线性算子。算子范数至多为 `C(1 + log N)^j`，其中常数和指数对该厚度族统一。

每个输出用 `Records` 重建同一个空间状态，并且 `Equation` 的三行都以原始输入为右端。结论是存在右逆，不要求所有解唯一。

## 消去两段误差

1. [高频解算子](../HighSolutionOperator/README.zh.md) 与[低频解算子](../LowSolutionOperator/README.zh.md) 都使用相同的五个输入坐标。`record_add` 和 `equation_add` 证明重建和方程可以逐项相加。
2. 由连续截断之和等于一，`merge` 得到合成右端 `u + (E₊ + E₋)u`。两个误差算子的范数都至多为 `N^(−1/100)`。
3. 对充分大的 `N`，误差和的范数不超过 `1/2`。`invert_error` 给出 `I + E₊ + E₋` 的双侧逆，其范数至多为 `2`。先作用这个逆，再作用 `T₊ + T₋`，就得到精确解。

## 范围

这里处理的是复数线性方程。实值条件、非线性修正和最终的嵌入几何结论需要各自的论证。

## 接续证明

[实值右逆](../RealRightInverse/README.zh.md)用一次频率反射共轭投影取得实解，不增加范数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingSolver.ExactRightInverseAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 188 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingSolver/ExactRightInverseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MovingSolver` 中 18 个声明，其中 16 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
