# 整圈波形的光滑性、对称性与通量

[`Pulse.build`](../../Migration/Carrier/Pulse/ReflectedPulse.lean) 对每个[局部振幅](../CubicMean/README.zh.md)选取一组内部波列。令 $\phi(q)=\arcsin|\sin q|$，把内部高度和密度扰动在 $\phi(q)$ 处取值，得到整圈函数 $y,V$。其余物理量按定义计算
$$
 z=y',\qquad B=\frac12\left(\frac{(1+V)^2}{(1+(z/\sin q)^2)^2}-1\right),
 \qquad I=(1+V)(\sin^2 q\, B)'.
$$

## 反射点和转弯点

`Family.absent`、`absent_z`、`absent_B` 和 `absent_I` 证明，在支撑外的开弧上这些函数恒为零。公式中的 $z/\sin q$ 在转弯点采用零延拓。反射映射本身在象限边界有折点，由于波形在这些点的邻域消失，反射后仍然光滑。

## 导数方向

记 $\sigma=\phi'(q)\in\{-1,1\}$。在内部区域，`z_eq` 和 `I_eq` 表明斜率与通量都要乘 $\sigma$。再求角导数时，两个符号相乘为一，因此 `z_q` 和 `I_q` 给出与原内部波形相同的导数值。

[`Family.middle`](../../Migration/Carrier/Pulse/CircleSymmetry.lean) 验证所有角度上的中间方程，分母 $1+V$ 严格为正。高度、密度和应变在两个反射下不变，斜率与通量在两个反射下变号。`OddReflection.ends` 给出它们在 $q=0$ 和 $q=\pm\pi/2$ 处的零值。

## 接续证明

[整圈波列的两条物理误差界](../CircleErrors/README.zh.md)在全部角度验证两条误差及任意阶快时间导数的估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Pulse.CircleSymmetryAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 66 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Pulse/CircleSymmetryAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Pulse` 中 154 个声明，其中 107 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
