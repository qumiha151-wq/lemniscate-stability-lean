# 曲率中心速度的积分估计

[共同圆盘](../../README.zh.md) · [投影和量纲还原](../../TurnCenterFlow/SignedMobility.lean) · [力估计](../CurvatureForceTest/README.zh.md)

固定单位向量 $e$。记 $v=N\cdot e$，$h=uv$，$g=3-u$。`Slice.force_normal` 对应
$$
 \int Fv\,ds=0,\qquad F=k_{ss}+k^3/2 .
$$
对 $k^2 T/2+k_sN$ 求导后积分就得到等式。结合 $\langle uv\rangle=0$，得到 $\langle h^2\rangle\le t^2$、$|\langle hg\rangle|\le t^2$。

`Slice.reflection` 展开 $2\langle gf\rangle f-\langle f^2\rangle g$ 的平方积分，再用柯西不等式。`Slice.many_speed` 和 `Slice.one_speed` 分别应用多圈和单圈的力下界。`Slice.speed_physical` 把结论写回弧长积分
$$
 \left|\frac{-2}{2\pi n}\int kFv\,ds\right|
 \le \beta\,\frac{2\pi|n|\cdot 2\int F^2\,ds}{(\int k^2\,ds)^2}.
$$
多圈用 $\beta=23t/20$，单圈在满足梯度下界时用 $\beta=13/25$。这里的输入是一条固定闭曲线。实际流上的时间求导另行核验。

## 复核

在 [TurnCenter](../../lakefile.lean) 运行 `lake build TurnCenterFlow.SignedMobilityAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 187 个模块，未变动的依赖按哈希复用。[公理检查](../../TurnCenterFlow/SignedMobilityAudit.lean)覆盖本次导入的 `MigrationGeometry.Flow.TurnCenter.Actual` 中 184 个声明，其中 149 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
