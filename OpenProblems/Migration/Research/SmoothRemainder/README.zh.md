# 第一修正的光滑误差界

[上一步](../FirstCorrection/README.zh.md)给出了误差的逐点恒等式。这里证明等式中的系数在步长 $e$ 穿过零时光滑，且有统一的导数界。第 10 节只需要 $e=1/n$。

设 $J$ 是紧时间集，慢曲线 $Y(t,a)$ 在 $J\times\mathbb R$ 的各点光滑且 $Z=Y_a\ne 0$。设 $K=[0,2\pi]\times J\times[0,2\pi]$，坐标按快相位 $x$、慢时间 $t$、慢相位 $a$ 排列。令 $E_e(x,t,a)=e^2\mathcal R(e,x,t,a)$，其中 $\mathcal R$ 为[显式系数](../../Migration/Carrier/CellCoefficient.lean)。如果慢曲线满足相位方程，上一组证明将其限制到 $a=ex$ 后与实际运动曲线的归一化法向误差相联系。

## 量词顺序

[`RegularOn.control`](../../Migration/Carrier/UniformCoefficient.lean)和[`Control.smooth_error`](../../Migration/Carrier/SmoothError.lean)给出同一个 $\delta>0$，使得每个 $k\ge 0$ 都有常数 $C_k>0$ 满足

$$
 \sup_{(x,t,a)\in K}\|D^k_{x,t,a}E_e\|\le C_k e^2
 \qquad (|e|\le\delta).
$$

不需要按导数阶数缩小 $\delta$。更强地，$\mathcal R$、$\widetilde Z=Z-e^2Q\overline{T_0}Z_{aa}$ 和 $1/\widetilde Z$ 的全部混合导数在 $[-\delta,\delta]\times K$ 上有界，这次还包括步长的导数。

## 为什么分母不会失控

1. 对[慢曲线的偏导](../../Migration/Carrier/SmoothPartials.lean)作联合微分，直接得到[构造中用到的所有量](../../Migration/Carrier/SmoothScheme.lean)。[商和差](../../Migration/Carrier/SmoothQuotients.lean)只在 $Z$ 和 $\widetilde Z$ 非零处取逆，[最终系数](../../Migration/Carrier/SmoothCoefficient.lean)中没有 $1/e$。
2. 在 $e=0$ 有 $\widetilde Z=Z$。紧性给出[统一的步长区间](../../Migration/Carrier/UniformSlab.lean)，使 $\widetilde Z$ 处处非零。
3. [固定参数的高阶导数](../../Migration/Carrier/ParameterJets.lean)仍光滑依赖参数。固定 $e$ 后对 $E_e$ 求导，常数 $e^2$ 可以直接提出。

这一步控制了近似曲线的误差。构造精确解还需要长时间反演和非线性估计。

## 接续证明

[长时间闭合近似解](../LongApproximation/README.zh.md)把相位上的估计转到完整曲线。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SmoothRemainderAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 38 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SmoothRemainderAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Modulation` 中 355 个声明，其中 255 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
