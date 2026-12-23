# 从实际离开时的曲线启动单胞演化

[`all_small`](../../Migration/Carrier/AffineCell/SubcriticalLaunch.lean) 证明，对已经构造的不稳定分支和每个充分小的正截断尺度 $d$，精确截断曲线 $\gamma$ 都能作为全局单胞解的起点。具体而言，存在一个锚定零点的光滑严格递增参数变换 $q$，满足
$$
 q(x+2\pi)=q(x)+2\pi,\qquad q'(x)>0,\qquad X(0,q(x))=\gamma(x).
$$
$X$ 是按等速参数构造的实际平面运动。

## 参数变换保留哪些量

设原始速度为 $\sigma$，一个周期的长度为 $\ell$，取 $r=\ell/(2\pi)$。[`toArc_step`、`back_d` 和 `back_smooth`](../../Migration/Carrier/AffineCell/ArcOrder.lean) 构造规范化弧长及其光滑逆映射
$$
 q(x)=r^{-1}\int_0^x \sigma(y)\,dy,\qquad
 (q^{-1})'(u)=\frac{r}{\sigma(q^{-1}(u))}.
$$
原始切线角由其单位切向量的导数恢复光滑性。令 $f=\theta\circ q^{-1}$。`lift_width` 用 $q$ 在一个完整周期上的双射证明角度振幅不变。`lift_energy` 通过变量代换给出
$$
 \frac1{2r}\int_0^{2\pi} f_u^2\,du
 =\frac12\int_0^{2\pi} k^2\sigma\,dx.
$$
`Draws.chord_eq` 验证位移也精确保留。于是原有的两个严格屏障条件可直接启动全局角度解。

## 还需衔接的部分

`branch_smooth` 证明原始离开轨迹在所有非正时刻联合光滑。这里已经识别了初始标记。后续仍要把左、右两段轨迹接成一个使用原始初值的光滑运动，并证明比较定理所需的大时间松弛。

## 接续证明

[在两种参数下消去切向速度](../TwoDrifts/README.zh.md)分别给出两个速度场，只要求各阶空间导数联合连续。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.AffineCell.SubcriticalLaunchAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1243 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/AffineCell/SubcriticalLaunchAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.AffineCell` 中 246 个声明，其中 186 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
