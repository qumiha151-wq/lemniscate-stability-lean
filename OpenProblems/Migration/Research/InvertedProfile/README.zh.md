# 相对角度的指数衰减和倒数时间延拓

[`pinned_decay`](../../Migration/Carrier/Flattening/PinnedDecay.lean) 研究物理时间 $t$ 下的相对角度
$$
 \varphi(t,x)=\theta(t,x)-\theta(t,0).
$$
对每个整数 $j\ge0$ 都存在 $C_j\ge0$ 和 $r_j>0$，使
$$
 \sup_x|\partial_x^j\varphi(t,x)|\le C_j e^{-r_jt}\qquad(t\ge0).
$$

## 从弯曲能量到逐点估计

令 $E_m=\int_0^{2\pi}|\partial_x^m\theta|^2\,dx$。把已经证明的能量衰减换到物理时间，先得到 $E_1$ 的指数衰减。周期分部积分给出
$$
 E_{m+1}^2\le E_m E_{m+2}.
$$
把上一组的一致界用在右边的高阶因子，就可以逐阶传递指数衰减。

相对角度在 $x=0$ 为零。每个正阶导数也由周期性和罗尔定理在某处为零。从一个零点估计振幅即可得到上述逐点结论。

## 时间无穷远处的加权极限

[`profile_space`](../../Migration/Carrier/Flattening/InvertedProfile.lean) 令 $s=1/t$，把 $s^{-n}\varphi(1/s,x)$ 在 $s\le0$ 置零。对任意非负整数 $n$，所有空间导数都联合连续地通过 $s=0$。这项结论只涉及空间求导。时间求导需要再使用演化方程。

## 接续证明

[等速单胞在时间无穷远处的光滑斜率](../ReciprocalFlow/README.zh.md)借助位移守恒和加权角度方程，补上时间正则性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Flattening.InvertedProfileAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1248 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Flattening/InvertedProfileAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Flattening` 中 103 个声明，其中 88 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
