# 薄椭圆在相位方程中的法向模式

[英文证明](Focus.tex) · [平面系统总定理](../../Migration/Focus/Theorem.lean) · [最佳常数](../../Migration/Focus/Spectrum.lean) · [负指数](../../Migration/Focus/Index.lean) · [Lean 核验记录](verification.json)

**两处急转弯只会额外产生一个接近平移速度的法向模式。** 我们固定椭圆的一次绕行，长半轴为 $a$，短半轴为 $b$，记 $\eta=b/a$。这个结论描述[前一份研究稿](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/e938d73fc5cc14b6a4236470ae466623c9eaa7b5/OpenProblems/Migration/Research/Phase/README.zh.md)中的二阶相位方程。它能解释椭圆压扁时的线性退化。

## 1. 平移、零模和法向运动

设 $E(x)=(a\sin x,-b\cos x)$，$g=E'$，$M=|g|^2$。研究固定密度 $M$ 的方程

$$
X_t=-X-D_*(D_*X_x)_x,\qquad D_*=\frac{M}{|X_x|^2}.
$$

在静止解 $E$ 附近取线性运动 $e^{-kt}u(x)$。正数 $k$ 表示衰减。当 $0<\eta\le 1/10$ 时，$|k|<2$ 内的全部非零特征函数如下。

| 衰减率 | 实维数 | 运动 |
| --- | ---: | --- |
| $0$ | 3 | [三个独立零模](../../Migration/WaveKernel.lean) |
| $1$ | 2 | 任意常向量，表示平移 |
| $k_\eta$ | 1 | 纯法向，位移向量每半周期重复一次 |

第三行的衰减率满足

$$
1+\eta\le k_\eta\le 1+\eta+47\eta^2,\qquad k_\eta<2,\qquad
\lim_{\eta\downarrow 0}\frac{k_\eta-1}{\eta}=1.
$$

对任意正轴比，复化后的平面系统没有非实特征值。在所有实衰减率 $k<4$ 处，没有能产生 $t e^{-kt}$ 项的非平凡二阶 Jordan 链。证明分别对两个切向分量、两个法向分量使用 Wronskian 恒等式。以上结论针对周期特征函数，未假设方程产生向前的有界演化算子。

## 2. 把急转弯写成有界积分核

令 $D=|g|$，$T=g/D$，$N$ 为 $T$ 逆时针旋转直角后的单位法向量，$r=ab/D^2$。令 $p=g\cdot u$，$h=N\cdot u$。原平面系统给出

$$
p''=-kp,\qquad \mathcal Lh=h''+(1+3r^2)h=kh+2ab\,p'/D^3.
$$

当 $p=0$ 时，每一个标量解都能[还原为真实的平面线性解](../../Migration/Focus/Coordinates.lean)。虽然 $r$ 的最大值达到 $1/\eta$，两个齐次解构成的格林核却能化为

$$
G(x,y)=\sin(y-x)\,T(x)\cdot T(y).
$$

右边的绝对值至多为一。对周期起点取平均，即得到一个显式积分算子 $H$。若右端项 $f$ 与两个齐次解正交，$h=Hf$ 就满足 $\mathcal L h=f$。记 $m(u)$ 为 $u^2$ 的周期平均，直接有

$$
m(Hf)\le (1+\eta)^{-2}m(f),\qquad
\|Hf\|_\infty^2\le (1-2\eta^2/3)\|f\|_\infty^2.
$$

当 $\eta\le 1/10$ 时，能对每个可解右端项选取解使 $m(h)\le C\,m(f)$ 的**最小**常数恰为 $k_\eta^{-2}$。

## 3. 为什么只有一个方向接近临界值

把相隔半周期的函数值相加和相减，就能把积分算子分成两部分。归一化切向量 $T=(T_1,T_2)$ 满足 $m(T_1)=a/(a+b)$，$m(T_2)=b/(a+b)$。在 $f$ 与 $T_1$ 正交的空间上，二次型的绝对值至多是 $m(f)/2$。这个结论只要求连续的单位向量在半周期后反向，并且两个坐标轴选成二阶矩的主轴，第一轴的二阶矩较大。

取试验函数 $f=T_1$。困难的乘积 $T_1T_2$ 是 $\log(a/D)$ 的导数乘一个常数。对 $\sin x\cos x\log^2(a/D)$ 分部积分，得到 $m(\log(a/D))\le 3$，从而保留了渐近式中的一次项。再对逼近最大值的函数列固定一个内积，就能证明最大值由一个连续特征函数取得。

## 4. 四个端点怎样给出负指数三

对周期 $C^1$ 函数的二次型

$$
I(h)=\left\langle (h')^2-(1+3r^2)h^2\right\rangle
$$

考察严格负定子空间。$D,\cos x,\sin x$ 张成一个三维例子。另一方面，一个零模恰在椭圆四个轴端消失。所有在这里消失的试验函数都满足 $I(h)\ge0$。沿另一个零模调整后，只需再指定三个端点值，就能令试验函数在四处同时为零。于是任何负定子空间都能线性单射到三维实空间。这补全了原相位稿末节的负指数计数。

## 5. 形式化范围

新证明在 Migration.Focus 中单列 18 个文件，复用 20 个既有 Wave 模块。Lean 4.33.1 从空的项目编译目录复核这 38 个模块。MigrationGeometry.Focus 下的 739 个声明仅依赖标准公理。[公理检查入口](../../Migration/Focus/AxiomAudit.lean)和[复核方法](README.md)可单独使用。

这里的积分、极限和指数计数都没有使用数值轨道。要借助相位方程给出一份全解析的闭曲线迁移证明，仍需构造非线性相位解，并证明四阶弹性流在所需时段内跟随它。原有的[自由流迁移核验](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/e938d73fc5cc14b6a4236470ae466623c9eaa7b5/OpenProblems/Migration/Native/FreeNormalVerified.lean)与[长度惩罚流迁移核验](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/e938d73fc5cc14b6a4236470ae466623c9eaa7b5/OpenProblems/PenalizedMigration/Native/PenalizedVerified.lean)继续使用各自的证明入口。
