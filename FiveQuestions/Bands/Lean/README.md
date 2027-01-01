# 单周期能谱的 Lean 核验范围

[定理与证明](../README.zh.md) · [有限区间证明](../Verification.zh.md) · [源文件](Bands.lean) · [编译和公理记录](verification.json)

在固定的 Lean 4.33.1、mathlib 缓存上直接编译，[Bands.lean](Bands.lean) 的 11 个定理没有编译警告，所列依赖均为标准公理。

- `force_balance`、`stress_balance` 由四个微分方程的点态导数假设推出两个原函数恒等式。`half_return` 核验末端第一积分为零时恢复支撑返回的代数步骤。
- `average_bound`、`oscillation_bound` 由加权方差和加权均值的估计推得二阶矩与点值界。
- `exchange_stationary` 证明能量在交换两端的不动参数处导数为零，前提为交换保持能量，且参数导数不等于一。
- `two_fibres`、`peak_only`、`zero_only` 处理左端开、右端闭的单峰转角函数。它们证明每个严格中间值恰有两个原像，峰值和零各只有一个。`single_fibre` 处理第二段严格单调的情形。
- `strict_lattice_gap` 在闭合分母至少为二时由单周期能量下界得到总能量大于 160。

单峰性、单调性、周期轨道与参数盒之间的对应、分裂的完备性及嵌入性仍由书面证明和区间程序承担。这里没有用全仓库旧版的公理审计替代新增部分的核验。


## 高精度界与闭合分母

[Count.lean](Count.lean) 的九个定理对应[整数计数](../Count.zh.md)。

- `inside_neighbours`、`farey`、`sharp_gap` 对任意有理开区间证明，相邻外侧分数及其中项分数足以确定首次进入的分母。
- `peak`、`left`、`right`、`at_floor` 对文中四组明确的整数逐一验证。每项同时包括有效范围和再增加一行时失效的证明。
- `correction`、`depth` 核验由残差控制距离及从对侧割线估计极值的步骤。

这九项依赖的公理见同一份[记录](verification.json)。将四个几何角夹入开区间的过程见[微分方程整数程序](../endpoints.py)。Lean 中的分母结论直接以整数为对象，未把几何夹逼或莫比乌斯求和程序引入为公理。
