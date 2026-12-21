# 调制波的法向力恒等式

第 10 节需要确定移动周期波的第一阶误差。下面的推导先保留每个点的位置和速度。[`Modulation.split`](../../Migration/Carrier/PointwiseDefect.lean)直接使用项目中实际曲线的法向量与弹性力。

## 速度的复对数导数

设 $U=X'$，$\rho=|U|$，$q=U'/U$。在 $U\ne0$ 的点有 $q=u+iv$，其中 [`LogarithmicSpeed`](../../Migration/Carrier/LogarithmicSpeed.lean) 给出 $\rho'=u\rho$，[曲率](../../Migration/Carrier/VelocityAngle.lean)等于 $v/\rho$。继续求导得到[精确公式](../../Migration/Carrier/ForceLog.lean)

$$
\rho^3 F=v''-3uv'-u'v+2u^2v+v^3/2 .
$$

式中 $F=k_{ss}+k^3/2$，$s$ 为弧长，撇号始终表示原参数的导数。计算包括[曲率梯度](../../Migration/Carrier/CurvatureLog.lean)和[对数导数的两阶导数](../../Migration/Carrier/LogarithmicJets.lean)，无需选择全局角度。

## 分解移动波

写 $U=ZT_0$，$T_0$ 为单位速平稳波的单位切向量，$N_0=iT_0$，$C$ 为该波的常应力，$k_0$ 为其曲率。现在令 $Z'/Z=u+iv$。由[乘积公式](../../Migration/Carrier/FrameProduct.lean)和[平稳波方程](../../Migration/Carrier/ForceRemainder.lean)，对任意速度 $V$ 有

$$
 |Z|^3(V\cdot N+F)
 = N_0\cdot\left(Z\bar Z^2 V-3C\overline{Z'/Z}\right)+R,
$$

$$
 R=v''-3uv'-u'(k_0+v)+2u^2(k_0+v)+\tfrac32 k_0v^2+\tfrac12 v^3 .
$$

[投影计算](../../Migration/Carrier/ProjectedVelocity.lean)解释了复系数 $Z\bar Z^2$ 的来源。令括号中的向量为零，唯一解是 $V=3C\,\overline{Z'}/(Z\bar Z^3)$。这正是辅助运动所需的形式。此处的唯一性针对整个向量等式，单个点上的法向速度只确定速度的法向分量。

这是逐点恒等式。要得到一致的二阶误差界，还需构造实际的近似曲线并估计上式的余项。

## 接续证明

[显式向量修正与逐点二阶误差](../FirstCorrection/README.zh.md)用平稳波的第二个周期原函数消去一阶导数误差。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.ForceIdentityAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 18 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/ForceIdentityAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Modulation` 中 131 个声明，其中 119 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
