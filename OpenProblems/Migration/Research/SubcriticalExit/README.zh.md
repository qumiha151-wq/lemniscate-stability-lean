# 非线性古解越过严格拉直阈值

[`ancient_ready`](../../Migration/Carrier/Departure/SubcriticalExit.lean) 选定同一条[单周期古解](../AncientCell/README.zh.md)。沿它截取充分靠近驻波的任意正振幅截面，都有

$$
\operatorname{span}<\pi,\qquad E\,\mathrm{step}<\mathrm{barrier}(\pi).
$$

这里 $\mathrm{step}$ 是一周期的水平位移，$E$ 是半倍曲率平方积分。两个不等式直接针对非线性曲线。

## 余项为什么不改变方向

把一次项的实际振幅记为 $d=\delta r$。`secant_graph` 将截面精确写成 $\mathrm{wave}+dW_dN$，在 $d=0$ 取 $W_0=\phi$。`secant_directions` 利用一致二阶误差，验证 $W_d$ 及其前两阶空间导数在 $d=0$ 处关于振幅和空间联合连续。

[`Directions.width_d` 和 `Directions.variation`](../../Migration/Carrier/Departure/CurvedVariation.lean) 对一般连续变化的周期方向成立。代入归一化的负特征函数，`secant_expansion` 给出

$$
\left.\frac{d}{dd}\operatorname{span}\right|_{0+}
 =\phi'(\pi)-\phi'(0)<0,\qquad
\lim_{d\downarrow0}\frac{E(d)-E(0)}{d^2}
 =\frac{\mathrm{ground}}2<0 .
$$

宽度公式直接比较角度的极差。能量公式先固定 $W_d$，在 $0\le t\le d$ 上对 $\mathrm{wave}+tW_dN$ 用两次罗尔定理，再利用二阶变分积分的联合连续性取极限。

## 对后续演化的含义

`Ready.straightens` 证明，从这些截面出发的任意满足 `Slice.Motion` 和 `Slice.free` 的全局正则延拓，能量和宽度都趋于零，单周期长度趋于水平位移，单位切向量一致趋于 $1$。该结论以给定这样的延拓为前提。

## 接续证明

[从单个收敛展开得到任意阶正则性](../SmoothBranch/README.zh.md)用方程恢复最高阶导数，把一次收敛展开提升到任意阶联合光滑。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Departure.SubcriticalExitAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 710 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Departure/SubcriticalExitAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Departure` 中 471 个声明，其中 369 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
