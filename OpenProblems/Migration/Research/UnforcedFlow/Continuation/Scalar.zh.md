# 用转角重建闭合参考曲线

[迁移问题总判据](../../../Migration/ScalarFinal.lean) · [八个模板的无条件定理](../../../Migration/ScalarCertified.lean) · [逐段检验](../../../Migration/ScalarTest.lean) · [终端形状](Factor.zh.md)

目标是找到光滑闭浸入曲线，在自由弹性流下从上半平面完全移到下半平面。这里允许自交，速度方程规定法向分量。[Archive.Covered.strict](../../../Migration/ScalarFinal.lean) 是**条件定理**。它把同一条真实全时解在正时间严格迁移的结论，归结为存档系数与表的对应、两条局部标量不等式、归一化法向误差平方积分以及重启真解的矩阵估计。后两项是目前的主要难点。

## 只指定一条角度路径

沿原始时间前进的第 $i$ 段，在逆向比较中编号为 $j=453-i$。设本段宽度为 $S$，逆向参数 $s$ 从 $0$ 增至 $S$，正向单位参数为 $u=1-s/S$。角函数 $f$ 取实值，空间周期 $p=2\pi$。在两端角函数之间线性插值，再加上各阶切比雪夫多项式减去自身的端点线性插值。这使所有相邻角函数自动接合，接缝不要求导数相等。

[初值恒等式](../../../Migration/ScalarInitial.lean)以 $2^{-114}$ 为单位，逐项处理常数和两个修正频率，证明 501 行主项和 2 行修正项给出指定角度。终点由[已核验的傅里叶多项式](../../../Migration/FactorEnd.lean)固定。中间角度和时间余项由[Archive](../../../Migration/ScalarArchive.lean)指定。原始存档的近似物理时钟在起点的导数比 $8^4$ 大约多 $1.595\times10^{-11}$，所以证明采用精确积分。

尖括号表示固定参数 $x$ 下的周期平均。记 $T=e^{if}$，$g=\langle T\rangle$，$D$ 为减去均值后取零均值周期原函数的算子，$Z=DT$。令

$$
H=f_{xx}^2-\tfrac12 f_x^4,\quad L=\langle H\rangle,\quad
U=DH-f_xf_{xx},\qquad R=\langle UT\rangle.
$$

周期分部积分给出法向速度向量的平均值为零，还给出
$R=-\langle HZ\rangle+\tfrac12\langle i f_x^3T\rangle$。
逆向重建满足

$$
\ell'=L,\quad \rho=8e^\ell,\qquad C'=-\rho R,\qquad t'=\rho^4,\qquad Y=C+\rho Z.
$$

$C$ 是参考曲线的参数均值。存在投影修正时，不能直接把它当作弧长质心。在最初的物理时刻，$\ell=0$，$C=9i/40$。$t$ 表示距离共同观察终点的物理时长，候选终点的 $t=0$。对各段作定积分即确定所有这些量。由此得到 [切向速度](../../../Migration/ScalarRates.lean)、[对偶公式](../../../Migration/ScalarDual.lean)、[精确时钟](../../../Migration/ScalarPiece.lean)、[所有标量接缝](../../../Migration/ScalarChain.lean)和[原曲线基点](../../../Migration/ScalarAnchor.lean)。

## 一个移动上界控制最高点

给每段一个关于 $u$ 的三次多项式 $B$，设

$$
G=C_y+0.007-\rho B(u),\qquad
G'=-\frac{\rho}{S}\{S(\operatorname{Im}R+LB)-B_u\}.
$$

如果大括号中的量非正，则 $G$ 沿逆向时间不减。在物理初始端 $B=0.029$，故 $G=0$。相邻段的 $B$ 连续，因而在候选终点 $G\le0$。[整数表](../../../Migration/ScalarTable.lean)给出的末值为 $-0.088669919099$。结合[无网格的形状上界](../../../Migration/FactorFinal.lean) $\operatorname{Im}Z\le0.088598$，得到整条参考终点的高度不超过 $-0.007$。此处完全保留了 $\rho$ 对两个量的共同影响。参见[单调性证明](../../../Migration/ScalarBarrier.lean)与[最高点公式](../../../Migration/ScalarTop.lean)。

另一条三次多项式 $E(u)$ 只用于估计对数尺度。若每段 $|SL+E_u|\le1/50000$，则由[积分比较](../../../Migration/ScalarEnvelope.lean)在全部时间上有 $|\ell-E|\le454/50000$。所有 $E$ 的控制点都在 $[-0.001,0.54]$ 内，初末值分别为 $0$ 和 $0.139148440530$。由 $e^z\ge1+z$，全程 $\rho\ge7.5$，末端 $\rho\le9.5$。以 $m$ 表示本段最大的 $E$ 控制点，同理有有理上界

$$
\rho\le r_*=\frac8{(1-(m+0.01)/4)^4}.
$$

[逐段检验](../../../Migration/ScalarTest.lean)中的两条微分不等式尚未对具体角度路径完成全区间证明。[三次多项式生成脚本](scalar_cubics.py)只用有理数构造候选控制点。每段取 21 个等距时刻的浮点诊断中，尺度误差最大约为 $1.505\times10^{-6}$，高度不等式左端减右端的最大值约为 $-6.62\times10^{-7}$。这些样本不作为证明前提。

## 由八个固定角函数控制 454 段

对于实三角多项式 $q$，取 $P_{11}(iq)$ 为指数函数的 11 次泰勒多项式。沿虚轴积分给出

$$
|\langle e^{iq}\rangle|\le|\langle P_{11}(iq)\rangle|+
\frac{\langle q^{12}\rangle}{12!}.
$$

右侧只用 0 至 12 次幂的常数项。每个模板仅有 48 对频率和零常数，系数分母为 $2^{30}$。Lean 把系数列当作整数多项式处理，按 $2^{640}$ 进位，每次乘法都携带系数上界。由[有符号系数提取](../../../Migration/ScalarDigit.lean)可知，中间低位的影响不足半个单位。于是可以准确读取[对应的常数项](../../../Migration/ScalarCentral.lean)，直接核验泰勒估计。**八个模板的平均方向模长都不超过 $1/15$**。此项[内核证明](../../../Migration/ScalarCertified.lean)没有读入外部矩值。[余项证明](../../../Migration/ScalarTaylor.lean) · [独立整数重算](scalar_moments.py)

写 $f=a+2\,\mathrm{Re}\sum_{k>0} c_k e^{ikx}$。若与所选模板的正频系数平方距离不超过 $9/50$，则由帕塞瓦尔等式，减去常数相位后，角度均方根距离不超过 $3/5$。单位圆参数化是 1-Lipschitz 的，所以 $|g|\le 1/15+3/5=2/3$。常数角的变化只引起整体旋转。另由

$$
\int_0^{2\pi} f_x^2\,dx=4\pi\sum_{k>0} k^2 |c_k|^2
$$

控制角度能量。把正频系数上界记为 $M_k$，其取值为两端模长的最大值加上高阶时间系数模长之和的两倍。每阶切比雪夫余项权重的绝对值不超过 2，故此上界覆盖整个时间段。若 $\sum k^2M_k^2\le1606$，角度能量便小于 $42000$，足以配合 $|g|\le2/3$ 和 $\rho\ge7.5$ 控制弯曲能量。[时间插值](../../../Migration/ScalarBox.lean) · [帕塞瓦尔等式](../../../Migration/ScalarParseval.lean) · [距离传递](../../../Migration/ScalarTransfer.lean)

对给定存档的外部整数复算，最大平方距离上界约为 0.17863035，最大加权平方和约为 1605.48661。Lean 已核验[表的 454 行整数比较](../../../Migration/ScalarTotals.lean)。[Cover](../../../Migration/ScalarCover.lean) 要求把角度端点和全部时间余项逐频对应到这些上界。完整存档到表的对应仍由 Python 进行，尚未得到全部 Lean 实例。

## 留给局部误差与真实解的条件

由 $Y=C+\rho Z$ 得 $Y_s=\rho(-R+LZ+Z_s)$。曲率弹性力随尺度按 $\rho^{-3}$ 缩放，乘以时钟导数后也只带一个 $\rho$。法向误差平方项带 $\rho^2$，空间长度元再贡献一个 $\rho$。因此 [mass_identity](../../../Migration/ScalarShape.lean) 给出恰好 $\rho^3$ 乘以只含本段角度的误差积分 $M$。

设 [原载荷表](../../../Migration/LabelLoad.lean) 为 $b_i$，则仍须对每段证明 $Sr_*^3\int_0^S M\,ds\le(5/4)^2\,2\pi b_{453-j}^2$。对均方根统一放宽四分之一后，[总预算](../../../Migration/ScalarAllowance.lean)恰好为 $4.95\times10^{-6}$，仍低于 $5\times10^{-6}$。还须对每条真实重启轨道验证 [Panel.Tube](../../../Migration/LabelPath.lean) 中的矩阵估计。只有这些条件与前述角度条件全部成立，才能把参考高度转为真实解在某一时刻全体纵坐标严格小于 $-0.001$ 的结论。

## 复核范围

在本目录用标准 Python 3 运行 `python scalar_replay.py` 可复算八个模板的泰勒估计、两表数字及 Lean 数据文件。传入 `--archive DIR` 还会核对原始存档哈希、接缝、初值、三次多项式以及距离和能量的系数上界。外部原始存档未随项目分发。可选的 `scalar_probe.py` 需要 NumPy 和原始存档，只作浮点诊断。Lean 使用项目锁定的工具链，入口为 [Migration.lean](../../../Migration.lean)。[核验记录](ScalarVerification.json)包含源码摘要、依赖摘要、声明检查及项目总入口公理审计。
