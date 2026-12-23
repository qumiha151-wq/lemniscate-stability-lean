# 单调材料标签和整周期逆映射

[`Interior.label_q` 和 `Interior.label_t`](../../Migration/Carrier/MaterialPhase/MaterialLabels.lean) 从[整周期守恒](../ConservedPeriod/README.zh.md)取 $P=F(-1,2\pi)>0$ 和 $p=2\pi/P$。定义
$$
 a(t,q)=p\left(\int_{-1}^t I(v,0)\,dv+\int_0^q m(t,y)\,dy\right).
$$
在 $t<0$ 有 $a_q=pm>0$ 和 $a_t=pI$。前一项积分正好补上后一项在下端点产生的通量。

## 整条实线上的逆映射

同一时刻，$a(t,q+2\pi)=a(t,q)+2\pi$。故 $a(t,q)-q$ 连续且有界，介值定理给出满射。结合严格单调性，得到唯一的全局逆 $Q(t,\cdot)$，且
$$
 a(t,Q(t,x))=x,\quad Q(t,a(t,q))=q,\quad Q(t,x+2\pi)=Q(t,x)+2\pi.
$$
这些等式保留了整圈绕行信息，后续求导时无需选择角度分支。

## 接续证明

[同时反演时间和材料坐标](../InverseAngles/README.zh.md)利用二维逆函数定理一次求出两个方向的偏导数，在转弯处同样成立。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MaterialPhase.MaterialLabelsAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 166 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MaterialPhase/MaterialLabelsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MaterialPhase` 中 178 个声明，其中 142 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
