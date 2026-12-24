# 在同一中点消去两端的偏移

[`two_ends`](../../SolitonClassification/Excess/TwoEnds.lean) · [径向出发](../FrozenDeparture/README.zh.md) · [证明索引](../LengthExcess/README.zh.md) · [研究稿第 2 节](../HighStress/LogarithmicLength.md)

在直径弧的两个方向上，设径向段和振荡段满足 `HalfWave` 的极限条件。在慢时间 $1/\gamma$ 处观察同一个点。`Opposed` 要求两种定向给出相同的旋转系数与相反的横向偏移。记 $d=R^{-2/3}$、$B=b/d$。取子列后有两个符号 $\sigma_L,\sigma_R\in\{-1,1\}$，同时满足

$$
 B\frac{\pi}{4\sqrt{3\gamma}}\longrightarrow
 -\frac{\sigma_L+\sigma_R}{2}C_{\rm f},
 \qquad
 J_L\longrightarrow\frac{\sigma_L-\sigma_R}{2}C_{\rm f}.
$$

这里 $J_L$ 取变换后的位置 $\mathcal D Y$ 在应力正交方向上的投影，再乘快速应力幅值的平方根。无需假设 $B$ 有界，只用 $b\to0$。

## 从两端读出旋转系数

对一个方向，先证明 $J-BH\to \sigma C_{\rm f}$，其中 $H$ 是实际曲线上测得的积分。再证明两个方向的 $H$ 都趋于同一个正常数。将两式相加，$J$ 恰好消去，故能直接解出 $B$。代回即得两个偏移的极限。

* [应力控制](../../SolitonClassification/Excess/WaveEstimates.lean)用缩放应力及位置模长，不要求切线本身在振荡段收敛。
* [跨尺度误差](../../SolitonClassification/Excess/IncomingTransfer.lean)从固定快速时间出发，在整个剩余区间上控制扣除漂移后的偏移。误差上界与起始快速时间成反比。
* [位置投影法](../../SolitonClassification/Excess/AxialAverage.lean)直接求出积分 $H$ 的极限，省去相位提升。

## 为什么只需位置和应力

将出发方向旋到正实轴。设 $U=Y'$，$W$ 为缩放应力，$w_0(t)=(2t-\gamma t^2)/3$。在慢时间坐标中，

$$
 H'(t)=\operatorname{Re}\left(\frac{W}{\sqrt{|W|}}\overline U\right),
 \quad Y\to 1-\gamma t,\quad W\to -w_0(t).
$$

把应力商在零点定义为零即可得到连续函数。由 $|U|=1$，有 $H'+\sqrt{w_0}\operatorname{Re}U\to0$。用正则化权重 $\sqrt{w_0+\varepsilon^2}$ 乘位置误差 $\operatorname{Re}Y-(1-\gamma t)$ 后加到 $H$ 上。对固定的 $\varepsilon>0$ 求导，权重导数乘位置误差的项趋于零，替换权重的误差为 $O(\varepsilon)$。最后令 $\varepsilon\downarrow0$，得到

$$ H(t)\longrightarrow\gamma\int_0^t\sqrt{w_0(s)}\,ds. $$

本页的定理适用于满足两侧条件的局部弧。将它用于长度接近首项下界的任意闭曲线时，还要从全局极限导出这些局部条件。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Excess.TwoEndsAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1532 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Excess/TwoEndsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Excess` 中 361 个声明，其中 238 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
