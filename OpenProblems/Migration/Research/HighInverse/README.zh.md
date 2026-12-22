# 非中心输入的共同近似右逆

[`LongPeriod.high_inverse`](../../Migration/Carrier/LongPeriod/HighInverse.lean) 对所有非中心余数类同时成立。[`HighPair`](../../Migration/Carrier/LongPeriod/HighPair.lean) 给出两种时间空间中的估计、相容性和线性性。

固定 $\eta>0$ 和阶数 $j$。给定任意正整数 $N$，写 $q/N=l+\xi$，$\xi\in[-1/2,1/2)$。令 $P_{\rm high}$ 只保留 $|\xi|\ge\eta$ 的输入频率。第 $j$ 阶范数是每个时间系数范数乘以 $(1+|q/N|)^j$ 后的绝对和。

Lean 构造了一对线性输出 $Y,Z$，$Y_\tau=Z$，满足

$$
|Z|_{j,p}+|Y|_{j+4,p}\le L |f|_{j,p},
\qquad
|Z+c\mathcal J_{\rm phys}Y-P_{\rm high}f|_{j,p}
\le \frac{Q}{N}|f|_{j,p},
\qquad
|Y|_{j,\infty}\le H |f|_{j,1}.
$$

常数不依赖 $N$、物理时间区间及其间包含的余数类数目。积分空间采用真正的 $L^1$ 等价类，一致范数空间采用连续路径。两者在共同输入上给出相同结果。输出无须限制在原来的频带内。

## 比研究稿省去的步骤

[第 10 节](../Simple/Simple.tex)先把相邻的非中心相位分组，再引入辅助宽度和截断。这里直接对[每个精确相位](../Noncentral/README.zh.md)求解，用[输入互不重叠](../ApproxAssembly/README.zh.md)和输出的三角不等式求和。由此可省去非中心部分的辅助小参数，误差直接得到 $Q/N$。

这里的算子是式 (10.5) 的主项。完整线性化还含慢曲线引起的余项。中心频率涉及两个平移方向，仍需单独处理。

## 接续证明

[中心输入与可逆频率权重](../SmoothingOrders/README.zh.md)给出中心输入的还原以及处理高阶导数和乘法误差的权重。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.LongPeriod.HighInverseAudit`。本组 7 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 254 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/LongPeriod/HighInverseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.LongPeriod` 中 266 个声明，其中 198 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
