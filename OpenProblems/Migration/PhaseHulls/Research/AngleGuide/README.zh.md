# 参考角的选择

[原稿第 3.2 节](../../../Research/PhaseHulls/StrictPhaseHulls.md) · [局部平均](../../PhaseHullFlow/LocalAverages.lean) · [参考角](../../PhaseHullFlow/AngleGuide.lean)

在区间 $[0,P]$ 上，`Angular.tent` 是关于测量点和中心均为 $1$-Lipschitz 的非负帐篷函数
$$
k_x(y)=\min\{y,P-y,\max(0,h-|y-x|)\}.
$$
它在两个端点均为零，且积分在所有中心上有统一正下界。用它对角度 $f$ 做归一化平均，再加一个仿射修正，使参考角 $F$ 满足 $F(P)-F(0)=f(P)-f(0)$。

`Angular.small_scale` 由高斯检验选取固定的小尺度，使任意比较步骤在该尺度上的角度振幅至多 $1/300$。`Angular.charts` 给出常数 $R$，只需选一次。参考角满足
$$
|f-F|\le 1/100,\qquad |F'|\le R,\qquad
\|F_{\rm new}-F_{\rm old}\|_\infty\le R\delta .
$$

最后一项来自将角度变化 $\delta q'$ 对 $k_x$ 分部积分，用已知的通量积分界控制。修正项也有同阶的时间误差，因为角度增量在两步之间保持不变。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.AngleGuideAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 404 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/AngleGuideAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 925 个声明，其中 688 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
