# 两条自由弹性流的比较

这里用两个空间导数的能量控制角度、平均位置和整条曲线。两条路径都是方程的真解，比较点取在相同的归一化时间 $\tau$。实际经过的物理时间可能不同，定理同时估计这个差值。

## 已在 Lean 中核验

* [唯一性和重启一致性](../../../Migration/ContinuationUnique.lean) 适用于任意两条满足相位方程的路径，不要求它们由同一构造产生。固定相位、等速尺度和初始曲线后，重叠物理时段上的逆时钟、位置和所选切向速度一致。
* [位置和时间的比较](../../../Migration/ContinuationComparison.lean) 只使用初始数据的界和物理时间上限，不要求沿轨道逐点输入高阶导数界。
* [全时轨道](../../../Migration/ContinuationOrbit.lean) 包含由同一初始相位出发的每一段有限真解。[实际初值](../../../Migration/ContinuationActual.lean) 的首段证书与该轨道相容。文件末尾的迁移定理**仍以真实终点高度为假设**。

以下沿用[全时延拓](README.zh.md)的记号。周期 $P=2\pi$，$\langle\cdot\rangle$ 表示均值，$D$ 表示先减均值再取零均值原函数。

## 一、差的能量

令 $u=f-g$ 为两条相位之差，记 $J_j(u)=\int_0^P|\partial_x^j u|^2$，$\mathcal E=J_0+J_2$。假定两条路径分别满足 $J_1+J_2\le B$，$B\ge 1$。由周期分部积分，$2J_1\le J_0+J_2$。[逐点估计](../../../Migration/ContinuationSup.lean) 给出 $|u|^2+|u_x|^2\le3\mathcal E(u)$。

令 $v=f_x$，$w=v_x$，$H_f=w^2-v^4/2$，$N_f=-5v^2w/2+vDH_f$。将平方差、四次方差分解为因子的乘积，再用带自由参数的杨氏不等式，得到

$$
 |D(H_f-H_g)|^2\le64B^3\big(J_1(u)+J_2(u)\big).
$$

[非局部项](../../../Migration/ContinuationStressDiff.lean) 这样受控后，[非线性比较](../../../Migration/ContinuationDiffForce.lean) 给出

$$
 \int|N_f-N_g|^2 \le C_B(J_1(u)+J_2(u)),\qquad
 C_B=125 B^2+1024 B^6+16384 B^5 .
$$

对称配对 $\int u(s)(u(t)+\partial_x^4u(t))$ 可以沿对角线求导。只在第一个参数上求时间导数，另一个参数由对称性处理。主项给出负的平方项，吸收交叉项后有

$$
 \mathcal E'(u)\le J_0(u)+2\int|N_f-N_g|^2
 \le(1+4C_B)\mathcal E(u).
$$

故 $0\le\sigma\le\tau$ 时 $\mathcal E(u(\sigma))\le e^2$，其中 $e^2=\exp((1+4C_B)\tau)\mathcal E(u(0))$。这直接给出[相位稳定性](../../../Migration/ContinuationStability.lean)及相同初值时的唯一性。

## 二、绝对位置

只控制曲线切向无法确定其平移。令 $T=e^{if}$，$\mathbf n=iT$，写 $X_\tau=rV$。有恒等式

$$
 V=\big(DH_f+i v^3/2\big)T+\partial_x(-w\mathbf n-v^2 T).
$$

求周期平均时右端的全导数消失。[这个消去](../../../Migration/ContinuationDrift.lean) 使平均速度的估计不再需要第三阶导数。两条路径之间满足

$$
 |\langle V_g\rangle|\le17 B^3,\qquad
 |\langle V_f-V_g\rangle|\le49 B^3 e .
$$

取两条路径的等速因子的共同上界 $R$。初始值分别为 $r,s$。令

$$
 d=|\log r-\log s|+\frac{\tau}{P}\sqrt{8B^3 e^2}.
$$

[尺度与时钟](../../../Migration/ContinuationEnvelope.lean) 的误差分别至多为 $R d$ 和 $4\tau R^4 d$。记初始平均位置差为 $\Delta_0$。先积分平均速度差，再用空间导数还原各点位置，得到

$$
 |X_f(\tau,x)-X_g(\tau,x)|
 \le\Delta_0+\tau R B^3(49e+17d)+P R(2e+d).
$$

对于给定物理时间上限 $T_*$，若初始尺度不超过 $L$，初始 $J_1/r$ 不超过 $E$，初始 $J_2$ 不超过 $Y$，则可直接取

$$
 R=L+E^3 T_*/P,\quad B_1=\max(1,ER),\quad
 B=B_1+\max(Y,1024 B_1^7).
$$

## 三、对迁移问题的意义

这些界适用于真实轨道的唯一性和连续依赖性。通用指数因子很大，尚不足以核验[已有计算机辅助正例](../Elementary/README.zh.md)的微小高度间隙。估计比较两条真解，并未把存在残差的近似轨道当作真解。将残差沿重启族传播、定量控制最终高度等工作仍待完成。

[源文件和公理审计记录](ComparisonVerification.json)
