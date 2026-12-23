# 保持分离所需的误差条件

[`Band.simple`](../../Migration/Carrier/SlowHeat/SheetGap.lean) 给出第 4 节末尾的几何判据。将高度写成
$$
 h(q)=G(q)+u(t,q)+R(q),\qquad t\le0,
$$
其中 $G,R$ 是可微的 $2\pi$ 周期函数，$G$ 偶对称，$u$ 为[奇对称热解](../OddHeat/README.zh.md)，$D_*\ge0$。若 $|R'|\le c$ 且 $\pi c<2e$，则
$$
 h(q)-h(-q)\ge (2e-\pi c)\sin q>0 \qquad (0<q<\pi).
$$
因此 $q\mapsto\cos q+i h(q)$ 是正则闭曲线，在 $[0,2\pi)$ 上单射。偶对称背景的大小无需受限。

## 两个转弯点

`odd_error` 对靠近 $0$ 与靠近 $\pi$ 的点分别沿较短的弧估计，得到 $|R(q)-R(-q)|\le\pi c\sin q$。`no_crossing` 证明这只需比较横坐标相同的点。

在 $\sin q=0$ 处，`even_derivative` 给出 $G'(q)=0$，`Band.turn` 给出 $u_q=d(t)\cos q$，其中 $d(t)\ge e>c$。故误差无法抵消转弯处的纵向速度。在其余位置，横向速度本身就非零。

应用于完整相位构造时，还需从非线性修正方程得到满足这个导数界的 $R$。

## 接续证明

[奇对称热解的斜率、厚度与第一谐波](../OddEstimates/README.zh.md)给出厚度的单调性、精确极限及全圈导数界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SlowHeat.SheetGapAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 7 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SlowHeat/SheetGapAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SlowHeat` 中 98 个声明，其中 73 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
