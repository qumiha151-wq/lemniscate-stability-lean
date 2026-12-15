# 如何从曲率值控制曲率的二阶导数

[Lean 总入口](../../../Migration/MildFinal.lean) · [单条真实解的估计](../../../Migration/MildRecovery.lean) · [一般四阶热方程](../../../Migration/MildWindow.lean) · [核验记录](MildVerification.json)

问题是能否让整条闭曲线从上半平面进入下半平面。研究中用一条近似路径，在每个时刻从该路径重新启动真实的自由弹性流。要把两者的偏差控制到终点，可以沿启动时间寻找首次达到误差阈值的地方。

这一节证明，**在下面的参考条件和闭界下，曲率二阶弧长导数达到阈值的情形自动排除。** 这样，首次接触时只须严格改进曲率值的误差。具体数据的验证和曲率值的严格改进仍是[条件定理](../../../Migration/MildValue.lean)的前提。

## 1. 先把二阶弧长导数写成转角的三阶导数

固定一次观察及其尺度 $r$，其中 $1\le r\le300$。在一条真实轨道上取常速坐标 $x\in\mathbb R/(2\pi\mathbb Z)$，速度记为 $R>0$。取实值周期切向角 $\theta$，用 $s$ 表示弧长。于是

$$
 \frac{R}{r}\kappa=\frac{\theta_x}{r},\qquad
 \left(\frac Rr\right)^3\kappa_{ss}=\frac{\theta_{xxx}}{r^3}.
$$

实际路径在物理时间中运动。用 $dt=R^4\,d\sigma$ 引入自然时间，[一条轨道](../../../Migration/MildOrbit.lean)覆盖从启动到观察的整个区间 $[0,b]$，包括 $b=0$。用已有的长度误差界和 $\rho\le15$ 推出 $R\le16$。自然时间长为 $d$ 的区间占用的物理时间因此至多 $16^4d$。[时间覆盖](../../../Migration/MildCover.lean)与[时钟换算](../../../Migration/MildClock.lean)允许跨分段接点。

## 2. 非线性项只需一个绝对值界

令 $v=\theta_x,w=\theta_{xx}$，用 $D$ 表示先减平均再取零均值的周期原函数。角方程为

$$
 \theta_\sigma=-\theta_{xxxx}+N,\qquad
 N=-\tfrac32v^2w+vU,\qquad
 U=D(w^2-v^4/2)-vw.
$$

令 $d=(160r)^{-4}$。在观察时刻之前的 $\min(b,d)$ 时间内，对每个时刻分别取经过角平移的参考函数 $q$。该时刻的自身尺度 $K$ 可不同于 $r$。要求 $K/r\le5/4$，并在观察尺度下满足

$$
 |q_x|/r\le1.9,\quad |q_{xx}|/r^2\le1.9,\quad
 |q_{xxx}|/r^3\le3,\quad |U(q)|/r^3\le20 .
$$

若窗口包含启动时刻，再要求启动转角的三阶导数至多 $3r^3$。这些都是[参考曲线条件](../../../Migration/MildReference.lean)。启动转角用实际闭合并重新参数化后的参考初值计算。

首次接触处仍有闭界 $|v-q_x|/K\le1/50000$、$|\theta_{xxx}|/K^3\le6$。换回尺度 $r$，[同一圆周上的比较](../../../Migration/MildSnapshot.lean)给出

$$
 |v-q_x|/r\le1/40000,\qquad |\theta_{xxx}|/r^3\le12.
$$

在尺度坐标 $rx$ 上对曲率差取步长 $1/500$ 的中心差分。差分商至多 $500/40000$，余项至多 $15/1000$。所以 $|w-q_{xx}|/r^2\le0.03$。利用
$w^2-q_{xx}^2=\partial_x((v-q_x)(w+q_{xx}))-(v-q_x)(\theta_{xxx}+q_{xxx})$
和[周期原函数估计](../../../Migration/ClockworkInterpolation.lean)，得 $|U|/r^3\le21$。于是 $|v|/r,|w|/r^2\le2$ 给出 $|N|\le54r^4$。后面放宽到 $64r^4$。[Lean 非线性估计](../../../Migration/MildForce.lean)

## 3. 只在窗口左端比较一次

记 $S_t=\exp(-t\partial_x^4)$。[圆周热核](Kernel.zh.md)给出 $\|\partial_x^m S_t\|_{\infty\to\infty}\le A_m t^{-m/4}$，其中 $(A_0,A_2,A_3)=(1.40,0.82,0.73)$。令 $a=\max(0,b-d)$，$\delta=b-a$。由[角方程的积分估计](../../../Migration/MildPhase.lean)，

$$
 |\theta_{xxx}(b,x)|\le
 |\partial_x^3 S_\delta \theta(a,x)|+
 4A_3\,64r^4\,\delta^{1/4}.
$$

这里也处理了积分上端的奇性。先把热核放到未来的时刻 $T>b$，对每个傅里叶系数求导，四阶主项相消。用绝对收敛的级数控制导数，再由[端点连续性](../../../Migration/MildEndpoint.lean)令 $T$ 降至 $b$。一般结论适用于空间阶数 $0\le m<4$，时间因子为 $4\delta^{1-m/4}/(4-m)$。

若 $b\le d$，直接把三个导数都放在启动角上。若 $b>d$，仅在 $a$ 处选择一次 $q$，分解成

$$
 \partial_x^3 S_d\theta(a)=
 \partial_x^2 S_d(\theta_x(a)-q_x)+ S_d q_{xxx}.
$$

第一项只含曲率值之差。各时刻所选的平移无须连续，也没有出现平移的导数。[分解](../../../Migration/MildSplit.lean)与[尺度估计](../../../Migration/MildScale.lean)给出两种情形共用的界

$$
 \frac{|\theta_{xxx}(b,x)|}{r^3}
 \le \frac{0.82\,160^2}{40000}+1.40\cdot3+
       \frac{4\cdot0.73\cdot64}{160}
 =5.8928<5.9<6 .
$$

在短窗口情形还可省去第一项。[一般角路径定理](../../../Migration/MildBound.lean)在 Lean 中输出较宽的 $5.9$。[真实轨道定理](../../../Migration/MildRecovery.lean)随后把这个常数转回几何量。闭界仍是连续延拓论证的一部分。

## 4. 核对数值前提与证明范围

从迁移项目根目录可运行以下命令。

~~~sh
python Research/UnforcedFlow/Continuation/mild_margin.py
lake build Migration.AxiomAudit
~~~

[有理数脚本](mild_margin.py)从既有记录筛出 1,360 对可能相遇的参考半段，保留接点另一侧的取值。把时间窗放大到 $(9r)^{-4}$ 时，共有 1,687 对。两个窗口的记录上界均满足 $K/r<1.211$，参考角的三个缩放导数分别小于 $1.741,1.646,2.851$，缩放切向速度小于 $14.182$。[复算输出](mild_result.json)

这些数值以原始记录给出的上界为前提，另假设启动转角的缩放三阶导数与参考值之差至多 $10^{-7}$。脚本没有从傅里叶系数证明这些前提。Lean 已独立核对[所有参考尺度的范围](../../../Migration/MildRoots.lean)。要得到具体迁移例子的无条件定理，还须完成参考数据、辅助矩阵和启动误差的核验，并在上述闭界下证明曲率值误差严格小于 $1/50000$。
