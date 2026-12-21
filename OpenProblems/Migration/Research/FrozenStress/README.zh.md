# 直接从法向速度方程得到能量耗散和拉直

[`Slice.Motion.straightens`](../../Migration/Carrier/FreeStraightening.lean) 从每周期位移 $(P,0)$ 固定的正则曲线族出发。若 $P>0$，法向速度是 $-F$，初始角宽小于 $\pi$ 且 $PE(0)<B(\pi)$，则角宽始终低于同一个 $D<\pi$，能量指数衰减，长度趋于 $P$，单位切向量一致趋于水平。此处假定曲线族已对所有非负时间给出。

## 从曲线坐标出发

以 $x$ 为固定周期参数，$ds=\sigma\,dx$。记 $T=(\cos\theta,\sin\theta)$，$N=(-\sin\theta,\cos\theta)$，$p=k_s$，$F=p_s+k^3/2$。[几何条件](../../Migration/Carrier/SliceStress.lean)要求 $\gamma_x=\sigma T$，速度 $\sigma>0$，切线角有周期提升。时间正则性见 [`Motion`](../../Migration/Carrier/CellMotion.lean) 与 [`Regular`](../../Migration/Carrier/TimeRegularity.lean)。曲线坐标、速度、角度、曲率联合连续，并在正时间有联合连续的时间导数。时间变量用实数表示，零点以前可取常值延拓。

## 时间求导时固定参考应力

在任意正时刻 $t$，把该时刻的量加下标 $0$ 并固定。应力满足

$$
 S_0=\tfrac12 k_0^2 T_0+p_0 N_0,\qquad
 \partial_x S_0=\sigma_0 F_0N_0 .
$$

在附近时刻给能量密度加上[一个周期全导数](../../Migration/Carrier/FrozenFlux.lean)

$$
 \frac12\sigma k^2+
 \partial_x\left[S_0\cdot\left(\gamma-\frac{Px}{2\pi}e_1\right)-k_0\theta\right].
$$

减去线性位移后，中括号回到相同的端点值。空间导数先展开，再在 $t$ 处求时间导数。$\sigma_t,\theta_t,k_t$ 的系数全部抵消，留下 $\sigma F N\cdot\gamma_t$。于是[第一变分公式](../../Migration/Carrier/FrozenDerivative.lean)为

$$
 E'(t)=\int F\,N\cdot\gamma_t\,ds .
$$

切向速度任意。取 $N\cdot\gamma_t=-F$ 即得 $E'=-\int F^2\,ds$。[角宽和能量的连续性](../../Migration/Carrier/SliceObservables.lean)覆盖零时刻，因此可以直接应用[屏障](../EnergyBarrier/README.zh.md)和[衰减估计](../Straightening/README.zh.md)。

## 接续证明

[法向力的直接线性化](../GraphLinearization/README.zh.md)将实际图的法向力、负特征方向与给定全时流的拉直接到一起。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.FrozenStressAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 98 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/FrozenStressAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier` 中 1072 个声明，其中 818 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
