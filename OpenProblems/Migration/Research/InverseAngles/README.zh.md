# 同时反演时间和材料坐标

[`Interior.lift_inverse`](../../Migration/Carrier/MaterialPhase/InverseAngles.lean) 对[材料标签](../MaterialLabels/README.zh.md)组成的二维映射
$$
 (t,q)\longmapsto(t,a(t,q))
$$
求逆。导数把 $(u,v)$ 送到 $(u,pIu+pmv)$，其逆把 $(u,w)$ 送到 $(u,(w-pIu)/(pm))$。正质量保证 $pm>0$，包括 $\sin q=0$ 的转弯点。

## 逆函数的两个偏导数

Lean 证明了开集上已有左逆时，局部光滑逆在像点附近就是该左逆。取 $t<0$，便得到联合光滑的 $Q(t,x)$，并且
$$
 Q_x=\frac1{p\,m(t,Q)},\qquad Q_t=-\frac{I(t,Q)}{m(t,Q)}.
$$
第二式是固定材料标签时角度的速度。常数 $p$ 在这一步抵消，之后仍会出现在物理时钟里。

## 接续证明

[以任意内部时刻为零点的物理时钟](../PhysicalClock/README.zh.md)验证指数收缩、逆时钟的光滑性，以及物理时间零在像区间内部。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MaterialPhase.InverseAnglesAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 167 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MaterialPhase/InverseAnglesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MaterialPhase` 中 193 个声明，其中 154 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
