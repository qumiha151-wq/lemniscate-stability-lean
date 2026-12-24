# 用两个有界原函数估计初始加权积分

考虑横坐标为 `N cos q` 的光滑周期浸入曲线。对任意位于水平线或其下方的观察点，目标是验证[整圈分离判据](../InitialCriteria/README.zh.md)要求的加权弯曲能量和长度上界。

## 两个尺度，一条微积分公式

记 `K(d,x)=d²/(x²+d²)³ᐟ²`，它有一个绝对值至多为一的原函数 `F(d,x)=x/√(x²+d²)`。

[`cap_majorant` 和 `cap_mass`](../../Migration/Carrier/WeightedOval/WeightedIntegrals.lean)对尖端尺度 `d>0` 证明

`K(d,sin q) ≤ 2 + (cos q · F(d,sin q))′`。

右边导数的整圈积分为零，所以左边的整圈积分至多为 `4π`，与 `d` 无关。

[`horizontal_mass`](../../Migration/Carrier/WeightedOval/WeightedIntegrals.lean)在两个半周期分别对 `F(1,a(N cos q−x))` 求导，得到水平投影权重相对 `N|sin q|dq` 的积分至多为 `4/a`，与 `N` 和中心 `x` 无关。

## 两组逐点条件

[`Bounds`](../../Migration/Carrier/WeightedOval/WeightedIntegrals.lean)允许每个点任选下列一组条件。

* 中段满足速度 `≤2N|sin q|`，曲率平方 `≤δ²³`。
* 端部高度 `Y` 满足 `δ⁴Y≥2`，且曲率平方乘以速度至多为 `δ¹⁸(δ⁴Y)³K(d,sin q)/16`。

[`Bounds.energy` 和 `Bounds.length`](../../Migration/Carrier/WeightedOval/WeightedIntegrals.lean)取 `a=δ⁴`，证明对所有 `Im z≤0` 同时有 `P≤δ¹⁸` 和 `δ⁵J≤1`。中段利用水平投影，端部利用竖直距离，整个证明无需在积分中选择分界点。对具体初值还需验证上述逐点条件及局部参照图像的误差。

## 接续证明

[初始曲率](../TipGeometry/README.zh.md)从高度的一、二阶导数推出中段和端部条件，并验证实际奇频带的端点估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WeightedOval.WeightedIntegralsAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1593 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WeightedOval/WeightedIntegralsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WeightedOval` 中 74 个声明，其中 50 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
