# 角度误差的耗散估计

[原稿第 3.2 节](../../../Research/PhaseHulls/StrictPhaseHulls.md) · [角度更新](../../PhaseHullFlow/RelativeAngle.lean) · [点态恒等式](../../PhaseHullFlow/RelativeIdentity.lean) · [积分估计](../../PhaseHullFlow/RelativeIntegral.lean)

记实际单位方向为 $\xi$，比较方向为 $\eta=(\cos\theta,\sin\theta)$，$Q=1-\xi\cdot\eta$。用[局部平均构造的参考角](../AngleGuide/README.zh.md) $\phi$ 定义
$$
W=1+2(\theta-\phi)^2,\qquad E=\int_0^P r W Q .
$$
导数 $W'$、$W''$ 均对角度差求取。由于 $|\theta-\phi|\le 1/100$，有 $1\le W\le 2$，$|W'|\le 1/20$，$W''=4$。

- `Relative.jump` 控制固定实际切向、改变比较角时的误差。`Relative.lin_sq` 控制角度一阶项对实际切向的依赖。
- `Relative.relative_identity` 将实际通量与比较通量中扩散系数相同的部分合并。`Relative.bulk` 给出对 $|\partial_a(\xi-\eta)|^2+Q|\theta_a|^2$ 的控制。`Relative.compare` 允许两个扩散系数有差，付出的额外项由系数差的平方乘以 $|\partial_a(r\xi)|^2$ 控制。
- 参考角的空间导数引入 $|r_a|Q$。`Relative.weighted_sup` 用 $Q$ 的平均值和导数积分控制该项。再用 $|Q_a|^2\le 2Q|\partial_a(\xi-\eta)|^2$ 吸收，`Relative.one_period` 的右端无需比较角的逐时能量上界。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.RelativeIntegralAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 407 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/RelativeIntegralAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 988 个声明，其中 731 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
