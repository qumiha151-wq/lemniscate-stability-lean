# 修正后的非线性高度和密度通量

[`Patch.construct_ratio`](../../Migration/Carrier/WaveFlow/CorrectedFields.lean) 给出统一的振幅区间，使修正后的非线性系数可以精确求出。这里 $h$ 是波数倒数，$Y=P+hU$ 是除去 $\sin q$ 后的高度，$V=V_0+hV_1$ 是密度扰动。

记 $L=\partial_q+\beta$，$M=\partial_q+2\beta$，其中 $\beta$ 是高度尺度的对数导数。在波形空间里构造
$$
 p=Y_\theta+hLY,\qquad p_\theta=Y_{\theta\theta}+hLY_\theta,
 \qquad Q=p_\theta+hLp.
$$
`Ratio.equation` 对应精确关系 $D(1+p^2)=1+V$。对 $|h|\le1$ 和紧集内的所有 $q$，都能用同一个区间 $|\lambda|\le\varepsilon$。以 $D-1$ 为未知量，所有构造都留在随负时间衰减的空间中。

## 两个待估计的量

令 $B=(D^2-1)/2$。`Ratio.vertical_small` 与 `Ratio.current_small` 分别验证下列两式在三个参数上联合光滑，且在零振幅处消失。
$$
 E=Y_r+D^2 Q-2h\beta Bp+h^2Y,
$$
$$
 J=D^2V_\theta-2D^3 p p_\theta+h(1+V)M B.
$$
这里用前两阶时间方程的右端来构造 $Y_r$。下一步需核对这些表达式的常数项和一次项，才能用[统一余项估计](../SignedRemainder/README.zh.md)证明误差界。

## 接续证明

[高度方程的一阶抵消与二阶误差](../VerticalResidual/README.zh.md)验证实际时间导数和高度方程的二阶误差。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.CorrectedFieldsAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 43 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/CorrectedFieldsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 1021 个声明，其中 758 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
