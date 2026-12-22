# 从真实末态保留两组斜率

[`linked_projection`](../../Migration/Carrier/Comparison/LinkedHistories.lean) 对选定的慢运动，在同一次非线性求解中保留两组斜率信息。`Linked.original` 直接得到之前的[真实运动及其几何结论](../RealizedProfile/README.zh.md)，所以两组估计与嵌入性、长度极限针对同一族曲线。

## 两个量

在终点保留手稿的慢修正 $U$，再记真实位置减去未平移主项的差为 $V$。`static_translation` 与 `static_position` 分别证明 $U_x$ 和 $V_x$ 的加权傅里叶范数为 $O(N^{-1})$。后者包括快修正。为取得 $j$ 阶的斜率估计，只需在已有的求解器中选用 $j+1$ 阶。

## 跨时间区间

[`trace_cap`](../../Migration/Carrier/Comparison/FourierTrace.lean) 逐个读取原区间某一时刻的傅里叶系数，在新区间将其视为常数路径。系数的上确界不会增大，因此任意新区间都适用同一个估计。这是将两种位置修正用于[法向误差估计](../GeometricError/README.zh.md)所需的联系。

## 接续证明

[与真实末态逐点相等的参考运动](../ComparisonInput/README.zh.md)把整个位置差放入参考运动，验证两种修正下的六阶空间界和法向误差。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Comparison.LinkedHistoriesAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 764 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Comparison/LinkedHistoriesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Comparison` 中 308 个声明，其中 216 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
