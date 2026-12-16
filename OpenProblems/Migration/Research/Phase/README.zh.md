# 闭曲线迁移研究中的相位方程

[英文证明](Phase.tex) · [一阶估计](../../Migration/WaveEdgeSharp.lean) · [只分离一个切向函数](../../Migration/WaveFinal.lean) · [公理核验](../../Migration/WaveAudit.lean) · [编译记录](verification.json)

**最简结论。** 把椭圆的短轴压得很小，按原来的参数观察，响应的导数可能变得很大。对这里构造的线性解，只要扣去一个沿切线的固定函数乘一个实数，剩下部分的位置和一阶导数就都能统一控制。这个实数只需做普通积分。水平和竖直的二次谐波已经能显示两种不同的发散速度。

这里研究的是用于探索 [Miura–Wheeler 第 1.2 节](https://arxiv.org/html/2404.12619v3#S1.SS2) 迁移问题的二阶辅助方程。原来的四阶自由弹性流有单独的[闭曲线迁移证明](../../Native/FreeNormalVerified.lean)。以下结果没有假定那份证明中的数值数据，也没有据此删去那份证明所需的数据。

## 1. 非线性方程中的标量

对任意固定的正周期密度 $M(x)$、常数 $a$ 和光滑正则周期解，记

$$
G=X_x,\qquad D=M/|G|^2,\qquad W=DG,\qquad V=X_t=-aX-DW_x .
$$

取 $R=(a|X|^2+|W|^2)/2$，直接微分得到

$$
R_t=D(DR_x)_x-|V|^2.
$$

* [最大值](../../Migration/WaveMaximum.lean)不增。若两个不同时刻最大值相等，则在整个时段中 $a>0$，曲线静止，像集为一个非退化椭圆，允许重复绕行。证明先用[移动的局部比较函数](../../Migration/WaveStrict.lean)传播严格不等式，再解[常系数振子](../../Migration/WaveEllipse.lean)。
* [终端约束](../../Migration/WaveReduction.lean)给出一组等价方程。把 $R$ 换成独立未知量 $Y$，令 $D=(2Y-a|X|^2)/M>0$，保留曲线方程并令 $Y$ 满足上面的热方程。只需在末时刻要求 $D|G|^2=M$，就能推出全时段的原方程。若末时刻有误差，[反向估计](../../Migration/WaveTerminal.lean)控制的是这个标量约束的误差。

## 2. 三个积分决定有无周期解

在平面上取 $a=1$，令 $E=A\cos x+B\sin x$ 为正向椭圆，$g=E'$，$M=|g|^2$。把位置、速度、$W$、$D$ 的一阶变分分别记作 $u,v,w,d$。于是

$$
u'=w-dg,\qquad w'=-u-v+dE,\qquad 2g\cdot w=dM .
$$

给定光滑周期外力 $v$，有周期解的充要条件为

$$
\int_0^{2\pi} g\cdot v\,dx=0,\qquad
\int_0^{2\pi} gv\,dx=0.
$$

第二个积采用复数乘法，实部和虚部各给一个条件。这三项只用到 $v$ 的一阶谐波。[全部解](../../Migration/WaveExplicit.lean)由积分和三个独立实常数给出。计算方法见英文稿第 5 节的公式 (12)。

## 3. 两个端点决定整个解的发散主项

令 $E=(\cos x,\delta\sin x)$，$0<\delta\le1$，且 $\sup|v|\le K$。记 $If(x)=\int_0^x f$，上横线表示一周期平均。令

$$
Q=I(g\cdot v)-\overline{I(g\cdot v)},\qquad
D_0=IQ(\pi),\qquad D_1=D_0+\delta I\operatorname{Im}(gv)(\pi).
$$

对每个周期解，[两个端点的恒等式](../../Migration/WaveEnds.lean)给出下表的下界。[同一个显式解](../../Migration/WaveEdgeSolution.lean)在全曲线上同时达到表中的上界。这里 $C=4\pi+\pi(8\pi+1)/2$ 与短轴无关。

| 观察量 | 对所有解的下界 | 构造出的解的上界 |
|---|---|---|
| 位移的最大模 | $\lvert D_0\rvert/(2\delta)$ | 左项加 $(C+\pi/2)K$ |
| 一阶导数的最大模 | $\lvert D_1\rvert/(2\delta^2)$ | 左项加 $CK$ |

例如[二次谐波](../../Migration/WaveSecond.lean) $v=(0,\cos 2x)$ 的位移可一致有界，但每个解的一阶导数最大模至少是 $8/(9\delta)$。取 $v=(\sin 2x,0)$ 时，两个下界分别为 $4/(9\delta)$ 和 $\lvert12\delta^2-8\rvert/(18\delta^2)$。

对构造的解还有[更精确的分解](../../Migration/WaveFinal.lean)，

$$
u(x)=-D_1\,\frac{\cos x}{2|g(x)|^2}g(x)+u_{\rm reg}(x),\qquad
\sup|u_{\rm reg}|+\sup|u_{\rm reg}'|\le C_* K .
$$

这里 $C_*$ 为绝对常数。第一项完全沿切向。若作无穷小换参，密度也随之变化，其修正由[换参公式](../../Migration/WaveGauge.lean)给出。

## 4. 核验到哪一步

上述方程、端点恒等式、上下界和分解已用 Lean 4.33.1 检查。52 个 Wave 文件包括公理检查入口，命名空间 MigrationGeometry.Wave 下的 812 个声明仅依赖标准公理。编译记录包含每个文件的源码散列与直接依赖。英文稿末节的负指数计数是补充的解析论证。

这些估计处理了固定时间的线性化问题。要用这一方法重新证明闭曲线迁移，还要构造经过两个光滑转弯的非线性相位解，并证明原四阶方程在所需时段内确实跟随该解。这里没有把退化的 $\delta=0$ 当作正则曲线。
