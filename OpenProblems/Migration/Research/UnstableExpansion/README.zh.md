# 单周期不稳定方向上的收敛展开

[`oriented_branch`](../../Migration/Carrier/Departure/UnstableExpansion.lean) 在[完备级数空间](../SeriesResponse/README.zh.md)中解出了非线性方程。设 $\phi$ 是单位负特征函数，取使角度宽度减小的符号，$\lambda>0$ 是对应特征值的相反数。

对任意固定空间权阶 $j$ 和充分小的正数 $\delta$，把位移、四个空间导数和时间导数写成六元组

$$
R(r,x)=\delta r\,(\phi,\phi',\phi'',\phi''',\phi^{(4)},\lambda\phi)(x)+r^2 S(r,x).
$$

在 $0<r\le1$ 上，`Exact` 证明代入后的几何多项式逐点为零，移动标架中的切向量与 $1$ 的距离至多 $1/18$。产生 $S$ 的强迫系数和至多 $B\delta^2$，因此六个级数各有一致的二阶余项界。

## 为什么不会在零振幅处损失精度

1. [`Flat.divide`](../../Migration/Carrier/Departure/PowerRemainder.lean) 通过级数因子分解约去 $r^2$。这是对整个级数的估计，在 $r$ 趋于零时仍然有效。
2. [`check_derivative`](../../Migration/Carrier/Departure/CellRemainder.lean) 识别原多项式的线性项。`quadratic_estimate` 给出约去 $r^2$ 后的差分估计。
3. `amplitude_ball` 在半径 $\delta$ 的闭球内使用收缩映射。解的范数自动缩小到 $B\delta^2$，`branch_equation` 再将求得的实部代回原多项式。

这里的 $\delta$ 固定一次项的系数，允许末端投影有二阶修正。把六个级数辨认为同一曲线的实际导数和证明后续拉直需要另外的论证。

## 接续证明

[从收敛展开得到单周期古解](../AncientCell/README.zh.md)验证了实际导数、原始方程和整个负时间区间上的二阶误差界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Departure.UnstableExpansionAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 706 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Departure/UnstableExpansionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Departure` 中 348 个声明，其中 271 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
