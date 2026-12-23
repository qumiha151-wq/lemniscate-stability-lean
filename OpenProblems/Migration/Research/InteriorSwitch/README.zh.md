# 把切换时刻移到内部并保留两阶误差界

[`near_target`](../../Migration/Carrier/MaterialPhase/InteriorSwitch.lean) 同时给出[收缩历史](../CorrectedHistory/README.zh.md)及文稿 (4.1)–(4.2) 的[完整剖面估计](../TerminalTarget/README.zh.md)。这里的切换点是任意充分接近零的负时刻 $\tau$，且每次都用该时刻作为物理时钟的零点。

## 只在末端使用二阶连续性

假设加权修正解具有前述内部正则性，并且 $y,y_q,y_{qq}$ 在闭半轴联合连续。由周期性，在紧矩形 $[-1,0]\times[0,2\pi]$ 上的一致连续性给出
$$
 \sup_{q\in\mathbb R} |\partial_q^j(y(\tau,q)-y(0,q))|\longrightarrow0,\quad 0\le j\le2 .
$$
这一步不要求零时刻有任意阶时间导数。

## 误差怎样合并

给定充分大的偶数 $n$，设修正迹 $Y(0,\cdot)$ 满足常数为 $C$ 的两档误差界。固定该 $n$ 后，在足够靠近零的所有负时刻，上式的差满足同一形式下常数为 $1$ 的界。于是
$$
 y(\tau,\cdot)=y_{\rm bg}(0,\cdot)+Y(0,\cdot)+[y(\tau,\cdot)-y(0,\cdot)]
$$
中最后两项可作为常数为 $C+1$ 的总修正，适用原有终端估计。允许的时间邻域依赖于 $n$ 和所取修正解。

本定理没有将任意固定的有限阶正则性提升为无限阶。角度方程仍需在开半轴内有光滑解。

## 接续证明

[四项背景至二阶的末端连续性](../ClosedTraces/README.zh.md)分别处理快脉冲和三个热解，再由修正的三项连续性和加权界核对切换条件。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MaterialPhase.InteriorSwitchAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1024 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MaterialPhase/InteriorSwitchAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MaterialPhase` 中 305 个声明，其中 241 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
