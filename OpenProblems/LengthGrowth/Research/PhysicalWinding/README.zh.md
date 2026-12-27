# 沿实际自由弹性流追踪弧长和相位

[原稿](../LongChords/MacroscopicPhase.md) · [局部平衡](../MaterialBalance/README.zh.md) · [绕数](../WindingPeriod/README.zh.md) · [弧长证明](../../LengthGrowth/LongChords/PhysicalWinding.lean)

## 初始端点

[`Geometry.SmoothStart`](../../LengthGrowth/LongChords/InitialTraces.lean) 明确采用原稿闭时间段上光滑的含义。初始位置族在零时刻附近有光滑正则延拓，流方程只在正时间使用。仓库通用的 `ForwardImmersion` 在端点只给到四阶空间导数连续，弯曲通量还涉及力的空间导数。

在 $t>0$ 由子弧平衡得到弯曲坐标的运动，速度连续至 $t=0$。`continued` 从初始位置积分该速度，在 $t\ge 0$ 恢复原有坐标。负时间的辅助延拓仅供微积分引理使用。

## 两条坐标和实际应力

[`coordinate` 与 `matched`](../../LengthGrowth/LongChords/PhysicalMotion.lean) 证明实际位置和速度满足运动估计所用的假设。平移原点取初始曲线上材料标签为零的点。两坐标共用弯曲质量和同一个逆映射。`rawAt` 是对实际应力除以 $K^2$ 后的投影，`dualAt` 是 $mW/|W|^2$ 的投影。

## 弧长与时间

`label_ct` 用标量原函数的严格单调性证明沿流的逆弧长映射联合连续。`tracking` 因此给出同一闭时间段上的振子族。`lost` 和 `paid` 证明其耗散就是实际耗散除以 $K^3$，时间积分至多为 $M^2$。`at_clock` 在任意变时钟切片上核对两坐标、几何相位和耗散。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.PhysicalWindingAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 241 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/PhysicalWindingAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 2313 个声明，其中 1640 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
