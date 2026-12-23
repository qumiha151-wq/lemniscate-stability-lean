# 奇对称热解的斜率、厚度与第一谐波

设 $Z=u_q$，$d(t)=Z(t,0)$，$D_*\ge0$。[`Band.d_mono`](../../Migration/Carrier/SlowHeat/OddEstimates.lean) 证明厚度随时间单调不减。对所有 $t\le0$，
$$
 e\le d(t)\le e+D_*,\qquad d_\infty=e+D_*/L,\qquad
 |d(t)-d_\infty|\le D_*\exp(8t).
$$
`Band.d_limit` 验证当 $t\to-\infty$ 时极限就是 $d_\infty$。常数 $8$ 来自去除第一谐波后最低的衰减率 $3^2-1$。

## 不在转弯点做除法

逐次比较相邻奇频的余弦，`cos_step` 得到
$$
 |\cos((2i+1)q)-\cos q|\le 2i|\sin q|.
$$
因此 `Band.slope_difference` 直接在全圈证明 $|Z-d(t)\cos q|\le2mD_*|\sin q|$。这在两端同样成立，并给出开区间上商的统一界。

`Band.Z_size`、`Band.Zq_size` 与 `Band.slope_time_bound` 分别给出
$$
 |Z-e\cos q|\le D_*,\qquad |Z_q+e\sin q|\le 2mD_*,\qquad |Z_t|\le4m^2D_*.
$$
这些是式（4.9）所需的时域控制。时间傅里叶估计还需处理正时间延拓及频率衰减。

## 接续证明

[保持正性的有限反射](../PositiveReflection/README.zh.md)以牛顿插值重写反射公式，给出所有非负热率的正下界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SlowHeat.OddEstimatesAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 8 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SlowHeat/OddEstimatesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SlowHeat` 中 117 个声明，其中 91 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
