# 从原始转角到闭曲线迁移的分段判据

[总定理](../../../Migration/LabelFinal.lean) 把自由迁移归结到一族分段参考数据。若能构造满足 `PanelInputs` 的数据，则从已验证的初值出发，存在正时间 $T$，使闭曲线在 $0$ 时整条位于 $y>0$，在 $T$ 时整条位于 $y<-0.001$。定理还给出所有正时间光滑、法向速度满足自由弹性流方程的浸入。这里允许切向速度和自交。

**已证明的是充分条件。** 已有表格的标量比较、变速换参、光滑延拓、真实解之间的拼接以及从节点到整条曲线的推断均由 Lean 核验。尚缺满足全部条件的具体参考路径。特别是，表中的数能否包住相应的几何量，仍需连接到实际的曲线和方程。

## 一次闭合修正

把平面看作复平面。每段的参数 $a$ 从候选终点向初始曲线增加，$x$ 为周期 $p=2\pi$ 的空间参数。输入为实值周期角 $f$、正尺度 $\rho$、基点 $b$ 和观察时长 $t$。记

$$
U=e^{if},\qquad g=p^{-1}\int_0^p U\,dx,\qquad
Y(x)=b+\rho\left(\int_0^xU(u)\,du-xg\right).
$$

这样 $Y$ 自动闭合。若 $f$ 连续、周期且非常值，则 $|g|<1$。写 $q=|U-g|$，原始坐标下的速度为 $\rho q$。把等速半径记为 $r$，有

$$
\int_0^p q^2\,dx=p(1-|g|^2),\qquad
r=\frac{\rho}{p}\int_0^p q\,dx\le \rho(1-|g|^2/2)\le\rho.
$$

第一式只需展开平方，第二式使用 $2q\le 1+q^2$。因此可以直接用 $p\rho$ 估计闭合后的总长度。[均值恒等式](../../../Migration/LabelMean.lean) · [原始曲线](../../../Migration/LabelRaw.lean)

## 先积分，再估计换参代价

固定弧长原点，令 $\lambda(0)=0$，$\lambda'=r/(\rho q\circ\lambda)$，则 $\lambda(x+p)=\lambda(x)+p$。矫正角 $\psi=f+\arg(1-ge^{-if})$ 的复对数分支位于右半平面。其导数满足 $|\psi'|q\le |f'|$。换元得到

$$
\frac1r \int_0^p |(\psi\circ\lambda)'|^2\,dx
 = \frac1\rho\int_0^p \frac{|\psi'|^2}{q}\,dx
 \le \frac{\int_0^p |f'|^2\,dx}{\rho(1-|g|)^3}.
$$

左边就是 $\int\kappa^2\,d\ell$。这个估计保留了原始的平方积分，因而既可使用傅里叶系数的平方和，也可使用粗略上界。对现有参考表，$\rho\ge 15/2$、$|f'|\le370$、$|g|\le 1/10$ 已足以使右边小于 $400^2$。这里对 $g$ 的宽松要求只用于弯曲能量。

[换参存在性](../../../Migration/LabelInverse.lean) · [角导数](../../../Migration/LabelAngle.lean) · [积分估计](../../../Migration/LabelBend.lean) · [数值门槛](../../../Migration/LabelPanel.lean)

## 原始坐标保留法向误差

设 $N=i(U-g)/q$，$D=(\rho q)^{-1}\partial_x$，$\kappa=f'(1-\operatorname{Re}(ge^{-if}))/(\rho q^3)$，$F=D^2\kappa+\kappa^3/2$。自由流的法向速度为 $-F$。观察时间随反向参数增长，所以要估计

$$
M(a)=\int_0^p \big(\langle\partial_aY,N\rangle-t'(a)F\big)^2\,\rho q\,dx.
$$

对 $Y(a,\lambda(a,x))$ 求导多出 $Y_x\partial_a\lambda$，它与法向正交。空间积分换元后，$M$ 原样保留。于是无需估计换参函数的时间导数。基点、原始转角、尺度及观察时长在接头相等便足够。弧长原点固定后，标签的唯一性和真实解的唯一性给出完全相同的观察曲线。段外光滑延拓不影响这个结论。

[曲率与弹性力](../../../Migration/LabelCurvature.lean) · [法向误差不变](../../../Migration/LabelDefect.lean) · [区间延拓](../../../Migration/LabelClamp.lean) · [拼接与首尾](../../../Migration/LabelJoin.lean)

## 反向编号与分段预算

参考数据按物理演化正序编号 $i=0,\ldots,453$。证明从候选终点倒推，使用 $j=453-i$。对第 $j$ 段，宽度为 $S_j$，谱参数为 $k_j$。观察时长满足 $t'_j=\rho_j^4$。若相应真实轨道在每个经过的开时间段符合[二阶矩阵条件](Square.zh.md)，平方范数的增长指数可取

$$
E_j=2\sum_{m=0}^j 1.005\, S_m k_m^4.
$$

穿过出发段的一部分时也可以用整段上界。由柯西不等式，法向路径代价至多为

$$
e^{E_j/2}\left(S_j\int_0^{S_j}M_j(a)\,da\right)^{1/2}.
$$

[逆时钟](../../../Migration/LabelTime.lean) · [部分时间段](../../../Migration/LabelStep.lean) · [累加](../../../Migration/LabelPath.lean) · [平方积分预算](../../../Migration/LabelRms.lean)

把正序表中的载荷记为 $B_i$。对原始曲线需要证明 $S_j\int M_j\le 2\pi B_i^2$。因表的空间测度为 $d\ell/(2\pi)$，这里恢复了 $2\pi$。这是一项时间平方积分要求。只控制各时刻范数的时间积分无法反推此式。

| 反向编号 $j$ | $m_j$ | 分配单位 $u_j$ |
| --- | ---: | ---: |
| 0–319 | 24 | 12 |
| 320–335 | 29 | 300 |
| 336–351 | 31 | 700 |
| 352–367 | 32 | 700 |
| 368–383 | 32 | 250 |
| 384–399 | 32 | 150 |
| 400–453 | 32 | 40 |

Lean 对嵌入的分数证明 $E_j/2\le 0.693m_j$，结合 $\log 2>0.693$ 得 $e^{E_j/2}\le 2^{m_j}$。再用 $\sqrt{2\pi}\le 2.51$ 与各行整数比较，得到 $2.51\,B_i\,2^{m_j}\le u_j/10^{10}$。总和为 $39600/10^{10}=3.96\times10^{-6}$，低于[指数加权估计](Response.zh.md)允许的 $5\times10^{-6}$。这个数是保守分配的上限。

[454 行几何门槛](../../../Migration/LabelTable.lean) · [网格与四个前缀](../../../Migration/LabelRate.lean) · [载荷分子](../../../Migration/LabelLoad.lean) · [预算求和](../../../Migration/LabelBlocks.lean)

## 端点和未完成的验证

末行给出条件上界 $\rho\le 19/2$、$|f'|\le 7$。后者由段内估计连续延拓到端点。故 $y=\operatorname{Im}Y$ 满足 $y''\ge-133/2$。对宽度 $h$ 的任一小区间，给 $y$ 加上以中点为中心的二次函数使之凸，得到

$$
\max y\le \max(y_{\rm left},y_{\rm right})+\frac{133}{16}h^2.
$$

取 $h=2\pi/2048$，修正量小于 $0.000079$。因此在 2048 个等距点验证 $y\le-0.0071$ 即足以保证整条曲线 $y\le-0.007$。[端点斜率](../../../Migration/LabelLimit.lean) · [弦高证明](../../../Migration/LabelGrid.lean)

还须构造原始分段数据，验证各段宽度、时钟和接头及与首段初值的对应，证明几何包络与时间平方积分估计，完成真实轨道的矩阵比较，并核验具体末端半径和节点高度。总定理中没有把这些未完成的条件作为公理。

在本目录运行 `python label_replay.py`，可从[七表输入](../Elementary/README.zh.md)再生三个数据模块，与本目录所在版本逐字节比对。需要标准 Python 3，脚本不改写文件。数值来源的复算与 Lean 对嵌入数值的证明是两项不同的检查。[复算入口](label_replay.py) · [审计记录](LabelVerification.json)
