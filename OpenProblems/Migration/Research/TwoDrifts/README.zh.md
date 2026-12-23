# 在两种参数下消去切向速度

[`Past.erase` 与 `Run.erase`](../../Migration/Carrier/AffineCell/TwoDrifts.lean) 分别处理释放之前的单胞分支和释放之后的全局角度解。两边用不同的标记速度，消去切向部分后都得到向量 $-FN$。

## 为什么允许时间方向只有连续性

在零时刻，已知等速解的任意阶空间导数连续延伸到初始曲线。要证明拼接后的时间正则性，不能预先使用两侧在零时刻联合光滑的假设。

[`Drift.labels`](../../Migration/Carrier/AffineCell/TimeContinuousLabels.lean) 对周期速度场 $v$ 只要求各阶空间导数联合连续。特征满足 $q_t=v(t,q)$ 和 $q(0,x)=x$。由
$$
 q_x(t,x)=\exp\!\left(\int_0^t v_x(s,q(s,x))\,ds\right)
$$
可知 $q_x$ 严格为正。`SpaceOrder.primitive` 在时间积分下逐阶求空间导数，证明标记保留这种正则性。方程在某个开时间段上光滑时，`Labels.inside` 也给出该时间段上的联合光滑性。

## 两个速度场

* 对已有的离开轨迹 $Z$，取 $v=-\langle T,Z_t\rangle/|Z_x|$。在零时刻以后冻结这个速度场，只用其非正时间的特征。
* 对等速解，取 $v=-A(\alpha)/\rho^4$。这里 $A(\alpha)/\rho^3$ 是切向速度，再除以速度 $\rho$ 才得到参数变化率。

这两个标记方程分别有解。将它们作用在相应的轨迹上并证明接缝光滑，是下一步。

## 接续证明

[拼接为全时间光滑的自由单胞](../GlobalRelease/README.zh.md)给出接缝上的光滑性和整个时间轴上的法向方程。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.AffineCell.TwoDriftsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1246 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/AffineCell/TwoDriftsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.AffineCell` 中 343 个声明，其中 249 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
