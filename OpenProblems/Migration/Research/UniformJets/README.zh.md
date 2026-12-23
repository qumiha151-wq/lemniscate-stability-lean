# 所有正阶空间导数在整个半轴上一致有界

[`spatial_bounds`](../../Migration/Carrier/Flattening/UniformJets.lean) 证明，对亚临界区域内从光滑周期初值出发的全局角度解 $\theta$ 和任意 $m\ge 1$，存在常数 $C_m$ 使得
$$
 \sup_{s\ge 0,\,x\in\mathbb R}|\partial_x^m\theta(s,x)|\le C_m.
$$
常数可以依赖初值和阶数。这里的 $s$ 是角度方程的时间。

## 一个上界同时管住所有时刻

[`Envelope`](../../Migration/Carrier/Flattening/HalfLineEnvelope.lean) 要求存在可求和的序列 $M$，使 $|\widehat u_n(s)|\le M_n$ 对一切 $s\ge0$ 成立。两个函数相乘时，上界直接卷积。这样无需对时间积分与频率求和交换次序。

[`prim_le`](../../Migration/Carrier/Flattening/CenteredPrimitive.lean) 处理非局部项。先减均值，再取原函数，再减均值。零频消失，非零频的振幅除以 $|n|\ge1$，原来的上界仍然可用。

## 从二阶到任意阶

将方程写为 $\theta_s=-\theta_{xxxx}+F$。已有的前两阶能量界给出 $|\widehat F_n|\le K$。对每个非零频率，`mode_control` 给出
$$
 |n|^4 \big(|\widehat\theta_n(s)|-|\widehat\theta_n(0)|\big)\le K.
$$
故二阶导数的新增上界只有 $K/n^2$，可以求和。

[`forcing_levels`](../../Migration/Carrier/Flattening/NonlinearLevels.lean) 说明，控制一阶至 $j+2$ 阶导数即可控制 $\partial_x^j F$。将上式中的常数换成它的逐频上界，就能控制角度的 $j+4$ 阶导数。于是每轮可再提高两阶。整个过程只涉及角度的正阶导数，无需给角度的常数模选定代表。

## 接续证明

[相对角度的指数衰减](../InvertedProfile/README.zh.md)把一致界与一阶能量衰减结合，控制所有空间导数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Flattening.UniformJetsAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1043 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Flattening/UniformJetsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Flattening` 中 69 个声明，其中 57 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
