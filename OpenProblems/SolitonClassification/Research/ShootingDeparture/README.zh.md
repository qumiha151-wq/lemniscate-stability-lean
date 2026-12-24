# 在指定弧长离开近直线区域

[`Box.depart` 和 `Box.shoot`](../../SolitonClassification/Spiral/ShootingDeparture.lean) · [旋转解的分步证明](../RotatingFamily/README.zh.md)

固定[启动区间](../ShootingFaces/README.zh.md)的 `L,A,q,K`。存在显式常数 `allowance>0` 和 `threshold`。对任意满足
`|b|≤allowance` 和 `R>threshold` 的参数，可以选择 `|c|≤A`，使从中心出发的解满足

$$ |u(r)|\le 2q\quad(L\le r\le R),\qquad u(R)=q. $$

其中弧长为 `s=r³`，`u=k/r+v/r²+F/r³`。这里指定的是到达 `q` 的位置，边界 `±2q` 用于控制整段轨迹。

## 旋转误差怎样处理

写 `δ=1/r⁴`，`A₀=u²`，`E=A₀+Z`。沿用启动区间的四个坐标，这次把分母中的 `L` 换为 `r`。第四个坐标为 `d`，`W=E+d²`。

* [微分不等式](../../SolitonClassification/Spiral/RotatingCone.lean) 中，旋转只在第三个方程引入 `−bδ`，用平方配方把它的代价控制到二次。
* [长区间估计](../../SolitonClassification/Spiral/RotatingPassage.lean) 证明 `A₀−Z−d²−100b²δ` 单调，得到 `W≤9q²`。对增长和衰减分量各减去 `256(bδ)²`，分别从右、左端估计。记 `f(a,b)=exp((a⁴−b⁴)/4)`，则

$$ E(r)\le18q^2 f(r,R)^2+2W(L)f(L,r)^2+1024b^2/r^8. $$

* [多参数射击](../../SolitonClassification/Spiral/ShootingDeparture.lean) 先证明在两侧初始斜率上，解必在统一的有限时刻内从相应边界离开。用首次接触及边界横截性，把附加方程的连续性和边界符号要求限制在已经达到目标的参数集合上。无须连续选择 `c`。

这里只处理出发段。还需证明在后续运动中能同时满足回返条件。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Spiral.ShootingDepartureAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1457 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Spiral/ShootingDepartureAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Spiral` 中 304 个声明，其中 225 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
