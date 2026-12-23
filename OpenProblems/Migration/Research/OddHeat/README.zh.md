# 奇对称热解怎样保持两条分支分开

[`Band.equation`](../../Migration/Carrier/SlowHeat/OddHeat.lean) 验证式（4.8）的有限正弦和确实满足 $u_t=-u_{qq}-u$。写 $j_i=2i+1$、$a_i=\varphi(j_i/m)$、$L=\sum_{i<m} j_i a_i$，则
$$
 u(t,q)=e\sin q+\frac{D_*}{L}\sum_{i<m} a_i e^{(j_i^2-1)t}\sin(j_i q).
$$
[`smoothBand`](../../Migration/Carrier/SlowHeat/OddModes.lean) 给出光滑截断的具体选择。以下估计也适用于任何非负递减且满足相同平台和支撑条件的系数，允许相邻系数相等。

## 为什么有正间隔

`abel` 对每个非负递减序列 $c$ 给出
$$
 2\sin q \sum_{i<m} c_i\sin((2i+1)q)
 \ge c_m[1-\cos(2mq)]\ge0.
$$
在 $t\le0$ 时，热因子保持系数递减。于是 $D_*\ge0$、$0<q<\pi$ 时，`Band.U_gap` 给出
$$
 u(t,q)-u(t,-q)\ge 2e\sin q .
$$
任意偶对称高度在差中抵消。误差若不具备对称性，还需要单独估计。

## 高度与端点斜率

由 $m^2/4\le L\le m^2$，`Band.U_size` 得到 $|u-e\sin q|\le4D_*/m$。`Band.ends` 和 `Band.tip` 验证在切换时刻，$0$ 与 $\pi$ 两处的导数恰为 $e+D_*$ 与 $-(e+D_*)$。

## 接续证明

[保持分离所需的误差条件](../SheetGap/README.zh.md)允许任意大小的偶对称高度，给出非对称误差的定量导数阈值。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SlowHeat.OddHeatAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 6 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SlowHeat/OddHeatAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SlowHeat` 中 85 个声明，其中 61 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
