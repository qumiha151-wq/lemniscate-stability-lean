# 简单闭曲线的切线转数

[`Degree.turning`](../../Migration/Carrier/TurningTheorem.lean)适用于任意正则、初始无自交的 $C^1$ 闭曲线。令 $P=2\pi$。`Turns X n` 表示速度处处非零，有一个连续实值方向角 $\theta$ 满足
$$
\theta(x+P)=\theta(x)+2\pi n .
$$
定理证明 $n=1$ 或 $n=-1$，且这个整数唯一。第 13 节中的微观扰动只需先核验嵌入性和正则性，便可应用此定理。

## 用一条弦同时看两端

对 $0<h<P$，记

$$
 S(x,h)=\frac{X(x+h)-X(x)}{\min(h,P-h)} .
$$

[导数平均值](../../Migration/Carrier/SecantAverage.lean)给出[连续延拓](../../Migration/Carrier/SecantField.lean)，两个端点分别是 $X'(x)$ 与 $-X'(x)$。由[嵌入性和正则性](../../Migration/Carrier/SecantRegular.lean)，向量始终非零。取[连续实值角](../../Migration/Carrier/GlobalArgument.lean) $A(x,h)$。

交换弦的两个端点时有 $S(x+h,P-h)=-S(x,h)$。因此
$$
 A(x+h,P-h)-A(x,h)
$$
是 $\pi$ 的奇数倍，由[连通性](../../Migration/Carrier/SecantLift.lean)得它是同一个常数 $d$。取 $h=0,P$ 并相加，得 $A(x+P,0)-A(x,0)=2d$。

选取横坐标最小的点 $y$，从 $y$ 发出的弦都在闭右半平面内，两个极限方向竖直且相反。[主辐角在这里连续](../../Migration/Carrier/SupportedSecant.lean)，所以 $d=A(y,P)-A(y,0)$ 只能为 $\pi$ 或 $-\pi$。[切线总转角](../../Migration/Carrier/SecantTurn.lean)就是 $2\pi$ 或 $-2\pi$。

## 接续证明

[任意非零转数与指定长度](../SignedCover/README.zh.md)证明转数守恒，核对反向和多重遍历下的法向速度方程。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TurningAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 163 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TurningAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Degree` 中 42 个声明，其中 33 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
