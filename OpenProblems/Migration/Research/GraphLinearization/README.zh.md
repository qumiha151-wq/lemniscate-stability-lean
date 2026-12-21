# 法向力的线性化与真实初值的拉直判据

[`Jet.force_zero_d`](../../Migration/Carrier/ForceDerivative.lean) 直接对平稳波的法向图 $\gamma_t=\gamma+t vN$ 求导，得到

$$
 \left.\partial_t F(\gamma_t)\right|_{t=0}=Jv.
$$

这与[能量的二阶变化](../GraphEnergy/README.zh.md)给出的算子相同。[`Jet.ground_evolution`](../../Migration/Carrier/GroundEvolution.lean) 把负特征方向和[拉直定理](../FrozenStress/README.zh.md)连接起来。取指定的单位负特征函数 $\phi$。对于充分小的 $t>0$，从 $\gamma+t\phi N$ 出发的任意全时正则周期自由流，其能量和角宽趋于零，长度趋于周期位移，切向量一致趋于水平。这里 $t$ 是初值扰动幅度，演化时间另计。定理假定全时流给定。

## 几何力的分子

以原平稳波的弧长参数为 $x$，下标 $x$ 表示该坐标下的导数，$s_t$ 为扰动曲线的弧长。令 $\sigma=|\partial_x\gamma_t|$，$q=\sigma^2$，$D=\det(\partial_x\gamma_t,\partial_x^2\gamma_t)$。用

$$
 R=D_xq-\tfrac32Dq_x
$$

得到[精确的三条空间微分关系](../../Migration/Carrier/GraphForce.lean)

$$
 k_t=\frac{D}{\sigma^3},\qquad
 \partial_{s_t}k_t=\frac{R}{\sigma^6},\qquad
 F(\gamma_t)=\frac{R_xq-3Rq_x+D^3/2}{\sigma^9}.
$$

在基准波处分子为零。对幅度求导，只需计算分子的一阶变化。Lean 同时验证了曲率和曲率弧长导数的变化。

## 为什么只需匹配初始坐标

[法向图的几何数据](../../Migration/Carrier/GraphSlice.lean)逐项满足周期曲线定义，[坐标和能量](../../Migration/Carrier/GraphTrack.lean)可直接代入屏障条件。给定相同的参数化曲线，两套数据由速度与切向量的唯一性得到相同的曲率，两个连续切线角之差是常数。因此[能量和角宽都相同](../../Migration/Carrier/TraceInvariants.lean)。结论无需指定演化使用哪一个角度提升。

## 接续证明

[调制波的法向力恒等式](../ForceIdentity/README.zh.md)直接用速度的复对数导数分解移动波的法向误差。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.GraphLinearizationAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 107 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/GraphLinearizationAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier` 中 1176 个声明，其中 906 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
