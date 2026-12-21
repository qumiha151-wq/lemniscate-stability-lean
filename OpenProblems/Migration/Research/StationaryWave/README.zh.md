# 不用奇异端点积分构造平稳弹性波

[第 8 节](../Simple/Simple.tex)需要一个单位速的平面波。沿波走 $2\pi$ 的弧长，切向量回到初始值，位置沿水平方向前进一个严格正的距离。[Lean 证明](../../Migration/Carrier/StationaryWave.lean)同时给出光滑性、无自交和自由弹性流的平稳方程。

## 选定相位

令 $q(u)=\sqrt{1+\sin^2u}$，定义

$$
 H(u)=\int_0^u\frac{dv}{q(v)},\qquad
 \lambda=H(\pi)/\pi,\qquad u(s)=H^{-1}(\lambda s).
$$

[换元](../../Migration/Carrier/WaveClock.lean)处处正则，因为 $1\le q\le2$。由[反函数求导和周期性](../../Migration/Carrier/WavePhase.lean)得到 $u'=\lambda q(u)$ 和 $u(s+\pi)=u(s)+\pi$。相位越过竖直切线时不必拼接两条局部分支。

## 从曲率恢复曲线

取 $C=2\lambda^2$，$k=2\lambda\sin u$，$p=k'$。[曲率方程](../../Migration/Carrier/WaveCurvature.lean)给出
$$
 p'=-k^3/2,\qquad p^2+k^4/4=C^2 .
$$

所以 $T=(k^2/(2C),-p/C)$ 是[单位切向量](../../Migration/Carrier/WaveTangent.lean)。在 $N=iT$ 的约定下，$T'=kN$ 且 $(k^2/2)T+pN=(C,0)$。[周期切线角](../../Migration/Carrier/WaveHeading.lean)在 $0,\pi$ 两点取到 $-\pi/2,\pi/2$，每周期净转角为零。

积分得曲线 $(\int_0^s T_1,-k/C)$。第一坐标单调。若它在某个非退化区间上为常数，区间内部就有 $k=p=0$，与 $C>0$ 矛盾。因此[横坐标严格递增](../../Migration/Carrier/WaveAdvance.lean)。

这是迁移研究稿的局部波形构造。由许多小波组成一条闭曲线并控制其非线性演化，仍是单独的证明任务。

## 接续证明

[周期波的负方向](../CellIndex/README.zh.md)用配平方和一个显式试验函数确定二次型的负指数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.StationaryWaveAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 8 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/StationaryWaveAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier` 中 151 个声明，其中 132 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
