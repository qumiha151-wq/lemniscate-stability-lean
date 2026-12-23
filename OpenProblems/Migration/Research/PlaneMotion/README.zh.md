# 从周期角度解还原单胞运动

[`Run.start` 与 `Run.physical_law`](../../Migration/Carrier/AffineCell/PlaneMotion.lean) 从全局角度解得到实际的平面运动 $X$。初始曲线若满足
$$
 \gamma'(x)=r e^{i\theta_0(x)},
$$
就取基点为 $\gamma(0)$，此时 $X(0,x)=\gamma(x)$，包括平移常数也完全固定。

## 位移和时间

令 $\rho(t)$ 和 $\alpha(t,x)$ 分别为物理时间下的速度与切线角。从随时间运动的基点积分 $\rho e^{i\alpha}$ 得到整条曲线。`Run.step_eq` 证明对所有 $t\ge 0$ 有 $X(t,x+2\pi)=X(t,x)+P$，`Run.nonzero` 证明切向量不为零。

角度方程时间下的向量速度除以 $\rho^4$，在物理时间中得到
$$
 X_t=\rho^{-3} A(\alpha) T-FN,\qquad F=k_{ss}+\tfrac12 k^3.
$$
`Run.free` 检查法向投影后，得到与单胞比较步骤使用的同一个零缺陷方程。

## 正则性范围

[`Run.jet_rows`](../../Migration/Carrier/AffineCell/PhysicalAngle.lean) 同时提高速度和角度的时间正则性，所需空间积分和空间导数均保留。`Run.smooth` 由速度方程得到 $t>0$ 时位置的联合光滑性。`Run.slab` 还给出包括零时刻的每阶空间导数的联合连续性。

初始曲线在这里使用等速参数。还需匹配离开平稳波时的原始参数，并处理零时刻的联合光滑性和大时间松弛。

## 接续证明

[从实际离开时的曲线启动单胞演化](../SubcriticalLaunch/README.zh.md)对每个充分小的截断尺度保留原始单胞的位移、能量和角度振幅。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.AffineCell.PlaneMotionAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1241 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/AffineCell/PlaneMotionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.AffineCell` 中 169 个声明，其中 128 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
