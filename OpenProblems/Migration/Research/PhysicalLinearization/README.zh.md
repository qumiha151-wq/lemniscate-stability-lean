# 原法向误差的完整线性化

[`Modulation.physical_linearization`](../../Migration/Carrier/PhysicalLinearization.lean)把[平移部分](../MovingHorizontal/README.zh.md)和[法向部分](../MovingVertical/README.zh.md)合并，恢复第 10 节原来的归一化方式。设 $Y$ 是紧时间集上的光滑正则周期慢解，$e=1/n$，$Z=Y_a$，$r=|Z|$，$c=r^{-4}$。步长条件来自[`RegularOn.control`](../SmoothRemainder/README.zh.md)。

## 直接求导的等式

在[近似解](../LongApproximation/README.zh.md) $X$ 上，令

$$
 H=U+(P/b)U_x-(Q/b)U_{xx}+ZN_0V,\qquad X_s=X+sH.
$$

取 $\mathcal E(X_s)=(\partial_\tau X_s\cdot N_s+F(X_s))/r$，慢速度 $r$ 对 $s$ 固定。定义 $S=N_0\cdot[(U_\tau-\kappa D\Phi(Z,Z_a)[eU_x,U_{xx}])/Z]$。则

$$
 \left.\partial_s\mathcal E(X_s)\right|_0
 =S+V_\tau+c\mathcal J V+
 e^2A(U_x/b)+e B(0,U_{xx}/b,0,0,U_\tau)+D(q_U)+e R(q_V).
$$

这里 $q_U$ 包含三至六阶空间导数及 $\partial_\tau U_x,\partial_\tau U_{xx}$，$q_V$ 包含 $V$ 至四阶空间导数及 $V_\tau$。$A,B,D,R$ 都是光滑线性映射值函数，在步长非零时分别关于两个相位周期。每个固定阶数的混合导数在基本周期方块上一致有界。

## 恢复原来的分母

设 $W=X_x\overline{T_0}$，则加权方程为 $|W|^3 r\mathcal E(X)$。近似曲线没有精确满足方程，对权重求导会多出一项。这里分别处理

* [逆权重的差](../../Migration/Carrier/WeightGap.lean)。用平方范数之差除以范数之和，可把 $(|W|^3r)^{-1}-r^{-4}$ 精确写成 $e^2$ 乘光滑函数。
* [速度的变化](../../Migration/Carrier/Unweight.lean)。商的求导给出 $-3\mathcal E(X)\operatorname{Re}(H_x\overline{T_0}/W)$，其中 $\mathcal E(X)$ 已经含有 $e^2$。

两项组成[同一个二阶修正算子](../../Migration/Carrier/NormalizedRemainder.lean)。代入[平移方向](../../Migration/Carrier/OriginalHorizontal.lean)和[法向方向](../../Migration/Carrier/OriginalVertical.lean)后，每项仍保留所需的步长因子。

这是原方程的导数公式和系数估计。它为 (10.5) 至 (10.7) 提供几何计算，还需验证傅里叶范数中的乘子界、反演和非线性收敛。

## 接续证明

[不用特征值计数的双向换基估计](../TwoWay/README.zh.md)给出第 10.3 节谱估计的一条较短路线。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.PhysicalLinearizationAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 142 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/PhysicalLinearizationAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Modulation` 中 939 个声明，其中 702 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
