# 单周期古解的任意阶指数衰减

[`Branch.decay`](../../Migration/Carrier/Departure/AncientDecay.lean) 给出文稿式（12.1）的混合导数估计。固定[同一个光滑展开](../SmoothBranch/README.zh.md)，以 $a^2$ 表示截断时的幂级数参数，$\lambda=-\mathrm{ground}>0$。对任意非负整数 $i,j$，存在与 $a,t,x$ 无关的 $C_{ij}$，使得

$$
|\partial_x^j\partial_t^i v_a(t,x)|
 \le C_{ij} a^2 e^{\lambda t}
\qquad (|a|\le 1/4,\ t\le 0,\ x\in\mathbb R).
$$

`Branch.trajectory_law` 和 `Branch.enters` 确认同一个位移给出满足原始方程、末端落入严格拉直区域的曲线。参数 $a^2$ 固定幂级数的取值位置。

## 为何不损失指数

写 $u=a e^{\lambda t/2}$。[`Strip.square_factor`](../../Migration/Carrier/Departure/PeriodicFactor.lean) 利用偶性和零点消失，把位移精确写成 $u^2 G(u,x)$。[`Segment.Good.smooth`](../../Migration/Carrier/Departure/SegmentDivision.lean) 用一段上的导数积分证明商在零点也光滑。

- 空间求导将 $G$ 替换成 $\partial_xG$。
- 时间求导将 $G$ 替换成 $\lambda G+(\lambda/2)u\,\partial_u G$。

两种操作都保留 $u^2$ 以及光滑性和空间周期性。`Branch.mixed` 证明迭代后的表达式等于真实混合导数，然后在紧集 $|u|\le1/4,\ 0\le x\le2\pi$ 上取界。

## 接续证明

[精确指定末端负模投影](../PrescribedExit/README.zh.md)用带符号平方根坐标求局部逆，按真实投影重新给出全部估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Departure.AncientDecayAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 717 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Departure/AncientDecayAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Departure` 中 693 个声明，其中 517 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
