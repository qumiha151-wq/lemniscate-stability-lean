# 普通自由流的弧长坐标

[局部比较定理](../DiskComparison/README.zh.md)使用实际弧长，而[匹配的普通流](../ActualReference/README.zh.md)沿用初始曲线的角参数。本组定理把任意光滑周期普通流改写成弧长坐标。

## 端点处的光滑性

[`metric` 和 `metric_smooth`](../../Migration/Carrier/LengthFrame/ArcCoordinates.lean)只在负时间给速度平方加一个光滑正项。该项及其各阶导数在零时刻都消失。由此得到全时间光滑、严格为正的密度，在所有非负时间都等于实际速度。

[`distance_onto`、`label_smooth` 和 `unit_cycle`](../../Migration/Carrier/LengthFrame/ArcCoordinates.lean)证明累计弧长沿实轴严格递增且满射，逆映射对时间和空间联合光滑。每绕一圈增加一个当前曲长。

## 换元后保持的几何量

[`curve_unit`、`frame_change` 和 `frame_bend`](../../Migration/Carrier/LengthFrame/ArcCoordinates.lean)给出单位速度、切线、法线、弹性力和曲率的换元公式。[`unit_free`](../../Migration/Carrier/LengthFrame/ArcCoordinates.lean)证明移动参数产生的附加速度与法线正交，因而普通流的法向方程保持不变。

[`all_labels` 和 `integrate_start`](../../Migration/Carrier/LengthFrame/ArcCoordinates.lean)证明曲线像集保持不变，并把初始弧长积分还原为带速度因子的角参数积分。

## 接续证明

[原角参数下的整圈分离判据](../InitialCriteria/README.zh.md)证明几何运动满足应力方程，把整圈正高度化为初始加权积分及精确图像的局部条件。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.LengthFrame.ArcCoordinatesAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1590 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/LengthFrame/ArcCoordinatesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.LengthFrame` 中 59 个声明，其中 49 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
