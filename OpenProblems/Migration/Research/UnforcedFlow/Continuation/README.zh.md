# 零转数闭曲线的全时延拓

给定一条光滑闭浸入，若总曲率为零，则存在同一组位置 $X$ 和切向速度 $A$，使每个 $T>0$ 上都满足自由弹性流的几何方程。结论也适用于已有误差证书的具体首段，不需要在首段之后指定数值轨道。

* [一般定理](../../../Migration/ContinuationGlobal.lean) 中的 `global_zero_turn` 取参数周期 $2\pi$，初始位置逐点等于给定曲线。任意周期 $P>0$ 的版本同时给出到等速参数的保向变换。
* [指定首段的全时解](../../../Migration/ContinuationReference.lean) 中的 `global_physical_interval` 保留了[首段物理解](../QuarterFirstPhysical.md)的物理时长、时钟、切向、相对位置和终端频谱估计。这里的具体曲线已作闭合修正、旋转 $\pi$ 和竖移 $9/40$。
* [解的精确定义](../../../Migration/AngularLocalFlow.lean) 要求闭时间段上的联合连续性，各时刻空间 $C^5$、周期、正则，内部有逐点时间导数满足
$$
 X_t=A\mathbf T-(\partial_s^2\kappa+\tfrac12\kappa^3)\mathbf N .
$$
其中 $s$ 是弧长。允许切向速度，尚未在此结论中消去它或断言时空联合光滑。

## 一、物理时间控制长度

取固定周期 $P=2\pi$ 的等速参数 $x$。写 $X_x=r e^{i\theta}$，$dt=r^4\,d\tau$。令 $v=\theta_x$，$w=v_x$，$K=\int v^2$，$Y=\int w^2$，积分均在一周期上且不除以 $P$。尖括号表示均值，$D$ 表示减掉均值后取零均值原函数。角度方程为

$$
 H=w^2-\tfrac12 v^4,\quad r_\tau=-r\langle H\rangle,\quad
 \theta_\tau=-\theta_{xxxx}+N,\qquad N=-\tfrac52v^2w+vDH .
$$

[对称配对](../../../Migration/ContinuationPairing.lean) 把时间微分放在无空间导数的一侧。这样只需角度的时间导数及各阶空间导数的连续性。[耗散恒等式](../../../Migration/ContinuationDissipation.lean) 给出

$$
 \frac{d}{d\tau}\frac K r=-\frac2r\int (v_{xx}+v^3/2)^2 .
$$

取 $E=1+K(0)/r(0)$。由于闭合，$1\le PK$。另一方面 $\int v^4\le K^3+Y$，因此 $\langle H\rangle\ge-K^3/P$。结合 $K\le Er$，得到[全程长度界](../../../Migration/ContinuationLength.lean)

$$
 \frac1{PE}\le r \le r(0)+\frac{E^3}P\,t.
$$

在到达物理时间 $T$ 以前，归一化时间不会超过 $T(PE)^4$，而 $K$ 也有统一上界 $B\ge1$。

## 二、二阶能量不能向上穿过阈值

令 $F=\int(\theta_{xxxx})^2$。周期分部积分及柯西不等式给出 $Y^3\le B^2 F$。[非线性项的估计](../../../Migration/ContinuationForcing.lean) 只需 $\|v\|_\infty^4\le4KY$ 和 $|DH|\le8B^2(1+Y)$。于是

$$
 Y'\le -F+\int N^2\le -Y^3/B^2+256 B^5(1+Y)^2.
$$

当 $Y\ge1024B^7$ 时右端非正，故 $Y\le\max\{Y(0),1024B^7\}$。这一步的[阈值证明](../../../Migration/ContinuationSecond.lean) 不用数值样条或网格。

## 三、从能量界到同一条全时曲线

上述界统一控制 $N$ 的每个傅里叶系数。非零频率 $n$ 经四阶热核积分获得 $1/n^4$ 的因子，乘以 $1+n^2$ 后依然可求和。零频率单独使用归一化时间上界。因此[重启数据的加权范数](../../../Migration/ContinuationSpectrum.lean) 一致有界。

[局部压缩映射](../../../Migration/ContinuationUniform.lean) 在该球上给出统一的正步长。若物理时间一直未到 $T$，反复以此步长延长就会违背归一化时间上界。所以[每个指定时间都可以到达](../../../Migration/ContinuationExtend.lean)。

依次要求到达物理时间 $1,2,\ldots$，每次保留全部旧轨迹。在重叠区间上，逆时钟和重建的曲线一致。[取并](../../../Migration/ContinuationUnion.lean) 后得到一条全时曲线。[固定的参数逆变换](../../../Migration/ContinuationLabels.lean) 让它在时刻零逐点回到原来的参数。

## 与迁移问题的关系

全时存在性排除了在目标时刻之前无法延拓的情形。它本身不提供终点位置。要在 Lean 内证明整条曲线迁移，还要把[误差比较](../Elementary/README.zh.md)连到实际解，控制初值变化、轨道误差及终点高度。全时延拓的解析论证不使用 454 个时间半段的估计。具体例子的首段结论沿用了已核验的整数证书。

[文件指纹与公理审计记录](Verification.json)
