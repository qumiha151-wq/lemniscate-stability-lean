# 两个方向的首次径向截面

[`Radial.radial_cuts`](../../SolitonClassification/NearMinimum/RadialCuts.lean) · [首次到达](../../SolitonClassification/NearMinimum/FirstRadialSection.lean) · [分类索引](../NearMinimum/README.zh.md)

这是[分类研究稿第 1 节](../HighStress/NearMinimumClassification.md)式（2）的证明。设 $L-\Lambda_* A\to0$ 且 $A\to\infty$。从回程中唯一的 $G=0$ 标记点向两个方向分别走，弧长为 $s$，令 $r=(1+s)^{1/3}$。使用向外定向的支撑量

$$
 Z=(k/r,\ k_s/r^2,\ -F/r^3,\ G/r^3),\qquad
 \ell=(Z_1+Z_2-Z_3)/3.
$$

Lean 中 `coord` 为 $3\ell$，分量下标从零开始。令 $q=3\lambda$，其中 $0<q<10^{-9}$。截面距离 $R$ 是 $|\ell|$ 首次达到 $\lambda$ 的向外弧长。

## 同一对子序列符号

先选取一次子序列和两端符号。对范围内的每个固定 $\lambda$，两个方向的首次截面最终都存在。各自满足

$$
 R/(DA)\to1,\qquad \ell(R)=\sigma\lambda,\qquad
 \sup_{0\le s\le R}
 \left\|Z(s)-(0,0,0,s/(1+s))\right\|_\infty \le 6\lambda.
$$

这对符号也给出[转数与旋转系数](../WindingLaw/README.zh.md)。它们的选取与截面阈值无关。截面处的完整四维数据收敛，按符号反射之后的极限是该截面上唯一的正向冻结轨道初值。

## 为什么较早的截面仍有同一符号

[`EarlierOrbit`](../../SolitonClassification/NearMinimum/EarlierOrbit.lean) 处理首次到达小球面之前的点。取冻结极限时，轨道在整个过去均留在小邻域内。若它与首次到达球面之间的快速时间差无界，则它向前也永远留在小邻域内。非平凡冻结轨道的应力投影向前无界，排除了这种可能性。因此每个非平凡极限都是同一条有向轨道的时间平移。

正向冻结轨道在此前的三个分量具有确定符号。结合后两个分量的单位圆恒等式，整个状态到轴向量的距离至多为 $3|\ell|$。这个界和[径向内段的一致估计](../TransitionCoordinates/README.zh.md)合起来给出上面的显式常数。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.RadialCutsAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1592 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/RadialCutsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 283 个声明，其中 216 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
