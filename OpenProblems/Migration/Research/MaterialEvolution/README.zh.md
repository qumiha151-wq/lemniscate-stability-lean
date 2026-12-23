# 从角度方程到精确材料演化

[`Interior.regular`、`Interior.follows` 和 `Interior.cyclic`](../../Migration/Carrier/MaterialPhase/MaterialEvolution.lean) 假设给定一个 `Interior X`，即满足角度方程、正性、嵌入性和商连续性的场，并有开半轴上联合光滑的高度、应变及通量，后两者为空间周期函数。取任意 $\tau<0$，令
$$
 Z(t,x)=R(t)(\cos Q(t,x)+i\,y(t,Q(t,x))),\qquad
 Y(T(t),x)=Z(t,x).
$$

## 核心等式

[逆角度的时间导数](../InverseAngles/README.zh.md)给出固定标签的输运项。用 $R'=\alpha R$ 和[材料应力等式](../MaterialRate/README.zh.md)，得到
$$
 Z_t=\frac{R^4}{p^2}\,\frac{\overline{Z_{xx}}}{Z_x\overline{Z_x}^{\,3}}.
$$
系数恰等于[物理时钟](../PhysicalClock/README.zh.md)的导数。在时钟的开像区间内，
$$
 Y_T=\frac{\overline{Y_{xx}}}{Y_x\overline{Y_x}^{\,3}},\qquad Y_x\ne0.
$$
曲线对材料标签为 $2\pi$ 周期，两个变量联合光滑。在物理时间零，它是参考曲线的保向重参数化。区间外补零只为定义全域函数，演化和正则性只在开区间内断言。

## 适用范围

这是从角度解到材料解的严格推导。构造满足假设的非线性修正场以及验证普通弹性流的末端分离是另外的步骤。

## 接续证明

[一个有界点就能保证整条相位曲线收缩](../ShrinkingHistory/README.zh.md)只用守恒质量与逆映射的绕行量控制曲长，并给出单次切换所需的收缩历史。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MaterialPhase.MaterialEvolutionAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 169 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MaterialPhase/MaterialEvolutionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MaterialPhase` 中 242 个声明，其中 195 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
