# 从两条微分不等式到有限系数比较

[总定理](../../../Migration/LocalFinal.lean) · [单段判据](../../../Migration/LocalCriterion.lean) · [整数复算](local_verify.py) · [全部 454 行](local_result.json) · [上一阶段的转角重建](Scalar.zh.md)

考虑光滑闭浸入曲线在自由弹性流下从上半平面完全移到下半平面的问题。这里负责控制参考路径的对数尺度和竖直位置。**Lean 已证明适用于任意有限时间次数和空间频率的判据。具体存档的 454 段通过了外部全区间整数检验。** 这两件事之间还差在 Lean 中逐段提供并核对实际系数，不能据此宣布真实流已经迁移。

## 为什么只用一次指数函数的泰勒展开

正向序号 $i=0,\ldots,453$ 对应逆向序号 $j=453-i$。本段宽 $S>0$，逆向时间 $0\le s\le S$，正向单位参数 $u=1-s/S$，令 $y=2u-1$。把转角表示为 $f=\pi+\operatorname{Re} F$，其中 $F$ 为 $y$ 的多项式，系数是 $x$ 的有限傅里叶级数。这个表示对[原路径](../../../Migration/LocalEncoding.lean)是恒等式。下文的 $q,V$ 均取各自级数的实部，$W$ 可以是任意复值级数。

以较少的项 $q$ 逼近 $\operatorname{Re} F$。要控制单位切向 $T=e^{if}$，给出 $W$ 后对任意坐标 $z=x,y$ 使用

$$
\partial_z(e^{-iq}W)=e^{-iq}(W_z-iq_z W).
$$

旋转不改变模长。从 $(0,0)$ 先沿时间方向走到 $(y,0)$，再沿空间方向到 $(y,x)$，路径长分别至多为 $1$ 和 $2\pi<7$。因而只需在原点给一次初值。设 $e_y$ 控制 $x=0$ 上的时间残差，$e_x$ 控制整段空间残差，$e_0$ 控制 $|W(0,0)-e^{iq(0,0)}|$，则

$$
\|W+T\|_\infty\le e_0+e_y+7e_x+d_0,\qquad
d_a\ge\|\partial_x^a(\operatorname{Re} F-q)\|_\infty .
$$

加号来自 $\pi$ 的半周旋转。原点处 $|q|\le4$，取指数级数的前 32 项，余项至多 $4^{32}/32!<10^{-15}$。全区间无需展开指数的大次幂，也没有随 $\|q_x\|_\infty$ 指数增长的因子。[时间运输](../../../Migration/LocalStart.lean) · [空间运输](../../../Migration/LocalTangent.lean) · [系数条件](../../../Migration/LocalDirection.lean)

## 平均值与原函数如何消去空间变量

尖括号表示 $2\pi$ 周期平均，$D$ 先减去平均再取零均值原函数。记

$$
H=f_{xx}^2-f_x^4/2,\quad L=\langle H\rangle,\quad
U=DH-f_xf_{xx},\quad R=\langle UT\rangle .
$$

令 $v=q_x,w=q_{xx}$，$A,B_2$ 分别控制两者的绝对值。取

$$
H_*=S(w^2-v^4/2),\quad a=\langle H_*\rangle,\quad
U_*=DH_*-Svw.
$$

由平方与四次方的因式分解，

$$
e_H=S\{d_2(2B_2+d_2)+2d_1(A+d_1)^3\},\qquad
e_P=S\{d_1(B_2+d_2)+Ad_2\}
$$

分别控制 $SH-H_*$ 和 $S(f_x f_{xx}-vw)$ 的绝对值。对零均值原函数，导数的误差至多 $2e_H$，一个周期内的振幅差至多 $14e_H$。零均值将这个振幅差转成绝对值上界。对 $k\ne0$ 还可用

$$
(U_*)_k=\frac{(H_*)_k+k^2 S(v^2)_k/2}{ik}
$$

计算速度。常数频率为零，因为 $vw=(v^2)_x/2$。令 $V$ 为近似速度，取 $\|U_*-V\|_\infty\le e_V,\ \|V\|_\infty\le M$。乘积平均只保留相反频率配对。写 $b=\langle V\,\operatorname{Im}W\rangle$，得到

$$
|SL-a|\le e_H,\qquad
|S\operatorname{Im}R+b|\le14e_H+e_P+e_V+M(e_0+e_y+7e_x+d_0).
$$

[应力和原函数](../../../Migration/LocalStress.lean) · [速度公式](../../../Migration/LocalVelocity.lean) · [平均值](../../../Migration/LocalMean.lean) · [合成误差](../../../Migration/LocalEstimate.lean)

## 一元多项式直接控制全段

设 $E,B$ 是[已确定的两条三次多项式](../../../Migration/ScalarTable.lean)。它们在 $u=(1+y)/2$ 处取值，下标 $u$ 表示对 $u$ 求导。检验三个条件

$$
|a+E_u|\le10^{-5},\quad aB-b-B_u\le-4\cdot10^{-7},\quad |B|\le1.
$$

把 $e_H,e_P,e_V,e_x,e_y,e_0,d_0$ 都限制到 $10^{-8}$，并令 $M\le1$，则中心速度的误差至多 $26\cdot10^{-8}$。再计入 $B$ 所乘的尺度误差，总共至多 $27\cdot10^{-8}$。因此

$$
|SL+E_u|\le1/50000,\qquad S(\operatorname{Im}R+LB)\le B_u .
$$

这就是 [Pass](../../../Migration/ScalarTest.lean) 的两个结论。后一条保证沿逆向时间 $C_y+0.007-\rho B$ 不减，故只需一侧上界。

计算时先合并相同时间幂和空间频率，用系数模之和控制绝对值。对只剩时间的实多项式，利用

$$
y^m=2^{-m}\sum_{k=0}^{m}\binom{m}{k}T_{|m-2k|}(y)
$$

化为切比雪夫系数。常数项取原值，其余系数取绝对值之和，就给出上界。两侧控制时才对常数项也取绝对值。[合并同类项](../../../Migration/LocalGather.lean) · [基底转换](../../../Migration/LocalPolynomial.lean) · [一元比较](../../../Migration/LocalComparison.lean)

## 外部复算和余量

[原始行](local_result.json)的数组从零开始编号，第 0 至 5 列为正向序号、加密级别、角度的时间次数和空间阶数、方向的时间次数和空间阶数。其余列以 $10^{-16}$ 为单位向上取整，负数也向上取整。每段先合成本段各项的误差，再取所有段的最大值。下列结果使用各段实际误差，比 Lean 通用定理中的统一容差更细。

| 全区间量 | 454 段中最大的上界 | 正向序号 |
|---|---:|---:|
| $\lvert SL+E_u\rvert$ | $0.0000015073441455$ | 437 |
| $S(\operatorname{Im}R+LB)-B_u$ | $-0.0000006496769167$ | 408 |
| $e_H$ | $0.0000000013802689$ | 303 |
| $e_x$ | $0.0000000015730868$ | 437 |
| $M$ | $0.0263740419199102$ | 425 |

[角度解码](local_angles.py)逐个核对原始文件摘要，并用整数还原两层二进制数据。$q,W,V$ 分别采用 $2^{-68},2^{-62},2^{-66}$ 为单位。浮点和 FFT 只提出候选截断和 $W$。检验以实部、虚部绝对值之和控制复数模，按正负两侧累计。复算时重新生成 $W$，不同计算平台可能产生不同候选，每个候选必须重新通过同样的界。

[二维卷积](local_algebra.py)按输出列数为步长把多项式编码成整数。若输入整数系数的实部和虚部绝对值总和为 $P,Q$，则输出每个分量的绝对值至多 $PQ$。所用基数 $2^w$ 满足 $2^{w-1}>\max(PQ,P,Q)$，故平移半个基数后，各位均在合法范围内。另以小规模直接卷积核对符号、配对、三次多项式与误差列。

在迁移项目根目录，用 Python 3、NumPy 和 gmpy2 运行以下命令。DIR 表示含 radau_tight_slabs 和 correct_early_slabs 的外部存档目录。切勿使用 Python 的优化模式。

~~~text
python Research/UnforcedFlow/Continuation/local_algebra_test.py
python Research/UnforcedFlow/Continuation/scalar_cubics.py --archive DIR --check Migration/ScalarTable.lean
python Research/UnforcedFlow/Continuation/local_angles_test.py --archive DIR --project . --full
python Research/UnforcedFlow/Continuation/local_verify.py --archive DIR --project . --jobs 4 --output replay.json
~~~

原始两层数据不在 GitHub 本次提交中。报告只保存界，不用摘要或外部程序输出替代 Lean 的证明。Lean 入口为 [LocalFinal.lean](../../../Migration/LocalFinal.lean)，项目锁定工具链，公理审计见 [LocalVerification.json](LocalVerification.json)。

## 仍未完成的证明

[Archive.Checks.strict](../../../Migration/LocalFinal.lean) 对同一存档要求四项条件。首先是本节的有限系数判据，其次是 [Covered](../../../Migration/ScalarFinal.lean) 中的模板距离与能量系数条件。具体数据到这两项的 Lean 证明仍需完成。还要核实每段归一化法向误差的平方积分和从中间时刻重新出发的真实解满足的[矩阵增长条件](../../../Migration/LabelPath.lean)。本节的位移上界只涉及参考曲线，尚不能单独推出真实解的严格迁移。
