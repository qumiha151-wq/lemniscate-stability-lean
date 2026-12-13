# 从法向残差到最高点的一次估计

这一节给出一条绕开逐点位移比较的证明路径。面对许多段近似轨道时，可以传递每段的法向 $L^2$ 代价，最后一次性推回所有点的高度。此处 $L^2$ 使用物理弧长测度 $d\ell$。

**已核验的总定理是充分条件。** [单段](../../../Migration/HeightWeightSeparation.lean) 和 [任意有限段](../../../Migration/HeightWeightFinal.lean) 都以首段已核验的真实全时解为结论中的曲线。具体数据与定理条件之间的对应还没有完整的 Lean 证明。

## 1. 先把时间误差并入初始残差

取一族初值 $\gamma_a$，记它们的真实自由弹性流为 $X(a,u,x)$。初值参数为 $a$，真实物理时间为 $u$，空间标签为 $x$。令 $t(a)$ 为观察时间，$Y(a,x)=X(a,t(a),x)$。在反向遍历参考路径时，$a=0$ 对应候选终点，观察时间为零。走到最后一个参数值时，初值就是待研究的曲线，观察时间等于目标时长。

记 $F=\partial_\ell^2\kappa+\kappa^3/2$，法向速度为 $-F$。对一个固定的 $a$，将 $c=t'(a)$ 固定下来，考虑

$$
W(u,x)=\langle\partial_a X(a,u,x),N\rangle-cF.
$$

它在 $u=t(a)$ 时正好是观察曲线 $Y$ 的法向变化率。对任意 $d>0$ 和 $u>d$，把附近轨道的时间改为 $u+g(b)$，其中

$$
g(b)=c(b-a)+c^2(b-a)^2/d\ge-d/4.
$$

由于 $g(a)=0$ 且 $g'(a)=c$，平移后解族在 $a$ 的法向导数就是 $W$。因此 $W$ 在所有正时间都满足同一个 [Jacobi 方程](../../../Migration/ResponseJacobi.lean)，也有 [归一化时间版本](../../../Migration/ResponseAngular.lean)。无需分别估计两个可能相互抵消的量。

[初始迹定理](../../../Migration/ResponseTrace.lean) 还证明 $W$ 在每个有限闭时段内对时间和标签联合连续，且

$$
W(0,x)=\langle\partial_a\gamma_a(x),N_{\gamma_a}(x)\rangle-cF_{\gamma_a}(x).
$$

关键是 [固定归一化时间求导](../../../Migration/ResponseView.lean)。若该时刻对应的物理时钟为 $T(a)$，在这一时钟下重建的位置记为 $U(a)$，则 $W=\langle\partial_a U,N\rangle+(\partial_a T-c)F$。在起点，$T$ 对所有初值恒为零。

## 2. 沿一条真实轨道传播平方积分

令 $M(u)=\int W^2\,d\ell$。[带切向速度的能量恒等式](../../../Migration/ResponseEnergy.lean) 把全部切向贡献写成一个周期全导数。由此得到 [精确变化率](../../../Migration/ResponseBalance.lean) $M'=2\mathcal Q_X(W)$，其中 $\mathcal Q$ 是代码中的 `form`。若对 $0<u<t(a)$ 有

$$
2\mathcal Q_X(W)\le P_a'(u)M(u),
$$

则 [积分因子估计](../../../Migration/ResponseGrowth.lean) 给出

$$
M(t(a))\le M(0)\exp(P_a(t(a))-P_a(0)).
$$

若这个上界不超过 $L'(a)^2$ 且 $L'\ge0$，则 $L(b)-L(0)$ 控制该段观察曲线的法向 $L^2$ 总代价。$P_a$ 可以随时间变化。该二次型上界仍是应用到具体例子时要核验的动力学条件。

## 3. 用指数权重读出最高点

令 $y=\operatorname{Im}Y$，$\alpha>0$，$w=e^{\alpha y}$，$J=\int w\,d\ell$。在任意常速闭曲线的最大值点和最小值点之间有两条互补弧。每条弧上的总变差都不小于极差，而 $|\partial_\ell w|\le\alpha w$。加起来，再用最小值不超过平均值，得到 [峰值界](../../../Migration/HeightWeightPeak.lean)

$$
\max w\le (1/\operatorname{Length}(Y)+\alpha/2)J\le Q^2J.
$$

设 $\int\kappa^2d\ell\le K^2$。仅用 [出发曲线的弯曲能量](../../../Migration/HeightWeightBending.lean) 就能同时控制每条真实解的曲率平方积分和长度倒数。可以取 $Q^2\ge K^2+\alpha/2$。

令 $V$ 是沿观察曲线族改变参数时的法向速度。[一阶变分](../../../Migration/HeightWeightVariation.lean) 与 [两次柯西不等式](../../../Migration/HeightWeightBound.lean) 给出

$$
J'=\int(\alpha N_y-\kappa)wV\,d\ell
 \le (\alpha Q+KQ^2)\|V\|_{L^2(d\ell)}J.
$$

其中第一项利用 $\int w^2d\ell\le Q^2J^2$，第二项利用 $\max w\le Q^2J$。因此从参考曲线出发，若其最高点至多为 $h$，长度至多为 $l$，法向总代价至多为 $D$，则每个终点标签都满足

$$
e^{\alpha y_{\rm end}}\le Q^2 l\exp\big(\alpha h+(\alpha Q+KQ^2)D\big).
$$

[单段定理](../../../Migration/HeightWeightControl.lean) 仅传递 $J$。[分段定理](../../../Migration/HeightWeightChain.lean) 允许各段使用不同的光滑延拓和标签。每个接头须验证下一段起点的加权积分不超过前一段终点。整个链只在最后一次使用峰值界。分段次序是从候选终点向原始初值回溯。

## 4. 本例的门槛与证据

在旋转并平移后的坐标中取 $\alpha=320000$，$K=400$，$Q=600$，于是 $\alpha Q+KQ^2=336000000$。取 $h\le-0.007$，$l\le60$，$D\le1/200000$。因为 $60\cdot600^2<49^5\le e^{240}$，有

$$
320000\, y_{\rm end} < 240-2240+1680=-320.
$$

所以 $y_{\rm end}<-0.001$。[数值门槛的 Lean 证明](../../../Migration/HeightWeightThreshold.lean) 不需要计算大指数的近似值。[真实曲线应用](../../../Migration/HeightWeightApplication.lean) 将几何比较和实际解族衔接。

[复算脚本](response_check.py) 先执行 [原七表核验](../Elementary/README.zh.md)，然后用同一批有理数重新计算三个量。运行 `python response_check.py` 可复核 [输出](response_result.json)。

| 量 | 由原表及其几何解释得到的条件上界 | 本次定理允许的上界 |
|---|---:|---:|
| 参考终点长度 | 57.811 | 60 |
| 各次出发的曲率平方积分 | 105547 | 160000 |
| 法向总代价，物理弧长测度 | 0.000000855 | 0.000005 |

前两项用修正曲线 $Y_x=\rho(T-g)$，其中 $g$ 为单位切向 $T$ 的参数均值。令 $v$ 控制角导数的绝对值，$\rho_-$ 为半径下界，则曲率平方积分至多为 $2\pi v^2(1+|g|)^2/(\rho_-(1-|g|)^5)$。第三项使用表中归一化测度 $d\ell/(2\pi)$ 的累计范数，须乘 $\sqrt{2\pi}$。它和点态位移上界量纲不同。

**仍待核验。** 有理数复算只确认输入表通过指定算术检验。还须把近似轨道的各段、闭合修正、等速标签、谱估计、源项与接头落实到同一批真实解上，核验端点围界。此处没有据此宣称实际迁移已经形式化完成。指数权重省去最终一步从逐点位移或逐点曲率控制到最高点的推理。原表中用于维持演化估计的其他检验仍在运行。

[此前的光滑依赖证明](Variation.zh.md) · [本次审计](ResponseVerification.json) · [原计算路径](../UnforcedTube.md)
