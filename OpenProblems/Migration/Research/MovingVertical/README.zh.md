# 法向扰动的完整导数

[`Vertical.differential`](../../Migration/Carrier/MovingVertical.lean)给出第 10 节 (10.5) 在加权方程中的精确形式。设 $\mathcal E_*=|X_x|^3(X_\tau\cdot N+F)$，$H=ZN_0 V$，$Z=Y_a(t,ex)$，$e=1/n$。取

$$
 q=(V,V_x,V_{xx},V_{xxx},V_{xxxx},V_\tau).
$$

在[长时间近似解](../LongApproximation/README.zh.md)上，

$$
 D\mathcal E_*[H]=|Z|^4 V_\tau+\mathcal J V+e\,R(e,x,t,ex)q .
$$

$R$ 是六个实变量上的线性映射，分别关于两种空间相位周期，在一个周期方块上有各阶光滑界。[`Vertical.error`](../../Migration/Carrier/MovingVertical.lean)证明余项的绝对值至多为 $C|e|\,\|q\|$。范数取六个分量绝对值的最大值。

## 两种误差来源

1. [`Vertical.dressed_frame`](../../Migration/Carrier/MovingNormalFrame.lean)给出 $H_x\overline{T_0}=Z(-kV+iV_x)+Z_x\,iV$。对它[再求三阶导数](../../Migration/Carrier/NormalProducts.lean)。每一项只要含有 $Z$ 的空间或时间导数，就能[提出一个 $e$](../../Migration/Carrier/AmplitudeDerivatives.lean)。所有项组成[两个光滑周期矩阵](../../Migration/Carrier/NormalInputsPeriodic.lean)，五个实际输入可[精确写成](../../Migration/Carrier/NormalFieldSplit.lean) $M_0q+eM_1q$。
2. [完整线性算子](../OperatorEstimate/README.zh.md)满足 $\mathcal A_e=\mathcal A_0+e B$。[冻结计算](../FrozenVariation/README.zh.md)给出 $\mathcal A_0M_0q=|Z|^4 V_\tau+\mathcal J V$。因此[求导后余项的系数](../../Migration/Carrier/NormalDifferential.lean)就是 $BM_0+\mathcal A_e M_1$。

以上控制的是实际几何微分及其周期系数。还要把这些界转入文稿的时空傅里叶范数。

## 接续证明

[原法向误差的完整线性化](../PhysicalLinearization/README.zh.md)把两个方向合并并保留所有小参数因子。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingVerticalAudit`。本组 15 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 132 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingVerticalAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Modulation` 中 855 个声明，其中 651 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
