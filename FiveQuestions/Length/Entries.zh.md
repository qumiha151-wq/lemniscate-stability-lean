# 曲率变号次数越过阈值的时刻

[定量的零点估计](PowerZeros.zh.md) · [混合窗口与耗散](Defect.zh.md) · [圆周极限](CircleLaw.zh.md) · [相邻大转角](Angular.zh.md)

设 $X_t=-(k_{ss}+k^3/2)N$ 是任意光滑闭合平面自由弹性流，$s$ 是弧长，$\theta$ 是实值切角提升。用 $Z(t)$ 记一圈内曲率**真正变号**的点数。只看 $t\ge t_0>0$。考虑内在长度单位和无量纲的数
$$
 P=\sqrt{L\int k^2\,ds},\qquad r_*=\frac L P,\qquad
 W=P-\frac1{r_*}\int_0^L |\theta(s+r_*)-\theta(s)|\,ds .
$$
$W$ 不受相似变换或参数起点的选择影响，保留转角的全部圈数。有 $0\le W\le P$。一段与单位圆同向或反向的长弧，在按 $r_*$ 归一后若恰有单位曲率绝对值，只有跨出该弧的窗口才会对 $W$ 有贡献。

对整数 $K\ge Z(t_0)$，记 $\mathcal B_K$ 为开集 $\{t>t_0: Z(t)>K\}$ 的各区间的左端点，包括可能的 $t_0$。每个这样的时刻都至少有一个**零应力点**
$$
                    k=k_s=0 .
$$

## 定理 1

存在绝对常数 $c>0$。若沿同一条流 $Z$ 无界，则对**每个**充分大的整数 $K$，都能在 $\mathcal B_K$ 中找到时刻 $s_K$，使
$$
          W(s_K)\ge c K^{9/16},\qquad
          U(s_K)=P(s_K)^2\ge c^2 K^{9/8} .                       \tag{1}
$$
必有 $s_K\to\infty$。不要求这些时刻是第一次越过阈值，也不要求每次只多两个零点。

因此下列条件等价。空集上的上确界按零处理。

1. 变号次数有界。
2. $W$ 在出现零应力点的时刻有界。
3. $\displaystyle\liminf_{K\to\infty}\frac{\sup_{\mathcal B_K}W}{K^{9/16}}=0$。
4. 每圈曲率零点总数有界，计入重数。

这些条件下，[增长公式](CircleLaw.zh.md)和[从闭合流提取开曲线的定理](Fronts.zh.md)都适用。特别地有
$$
                          L(t)=O(t^{1/4}\log t) .
$$
例如，只要**每次出现零应力点时** $U$ 有统一上界即可。这里允许 $U$ 在其他时刻无界。若普遍对数上界有反例，它必对每个大阈值都出现 (1) 的几何现象。还没有证明任何闭合流都能避免 (1)。

## 1　把同一条曲线上的不同尺度联系起来

在任意时刻 $t_b$ 以任意 $r>0$ 重新计时，设
$$
 \rho=(r^4+2(t-t_b))^{1/4},\quad \tau=\log(\rho/r),\quad
 dx=ds/\rho,\quad u=\rho k,\quad q=L/\rho .
$$
点号指 $\tau$ 导数。用[窗口定理](Defect.zh.md)中的
$$
 f=2u_{xx}+u^3,\quad d=(|u|-1)^2,\quad e=(f-u)^2,\quad
 D=\int(d+e)\,dx,\quad H=\int(1+u^2)\,dx.
$$
重取时间不改变方程。原文的量 $A$ 记为 $A_\rho$，有
$$
 \int d\le A_\rho,\qquad
 \dot A_\rho+c(A_\rho+D)\le C\mathcal M,\qquad
 \mathcal M\le\epsilon D+C_\epsilon Z^{3/2}.                         \tag{2}
$$
最后一式用固定高度的交替样本数至多为 $Z$。在周期提升上置
$$
 W_a(u)=\int_0^q \min_{\sigma=\pm1}
                \frac1a\int_x^{x+a}(u(y)-\sigma)^2\,dy\,dx
       = H-2\int_0^q\left|\frac1a\int_x^{x+a}u\right|dx .
$$
这里 $a$ 是无量纲窗口长度。任意固定 $0<l<h<\infty$，所有 $l\le a,b\le h$ 有 $W_a\le C_{l,h} W_b$。当 $a\le b$ 时直接用同一个符号和包含关系即可。当 $a>b$，用步长 $b/2$ 的若干个长 $b$ 的窗口覆盖长 $a$ 的窗口。设各自最优符号为 $\sigma_i$，最小平均为 $E_i$。在相邻交叠区积分给出
$$
 |\sigma_{i+1}-\sigma_i|^2\le4(E_{i+1}+E_i).
$$
用第一个符号估计全部窗口，逐项用三角不等式后对 $x$ 积分，即得比较。整个证明不要求 $q\ge h$。

写 $j(x,a)=\int_x^{x+a}u$。原文的 $A_\rho$ 是把 $W_a$ 中的 $|j|$ 换成 $\psi(j)$ 后，以概率权重 $a\chi(a)\,da$ 平均，$R\le a\le2R$。若 $\psi(j)\ne|j|$，则 $y=|j|/a$ 满足 $y\le1/4$ 或 $y\ge2$，有 $y\le 2(y-1)^2$，而 $(y-1)^2$ 由窗口的最小平均控制。故
$$
           A_\rho\asymp W_1(u),\qquad
           \mathcal M\le W_{8R}(u)\le C A_\rho.                      \tag{3}
$$
中间一步因为无论选哪个符号，异号部分的曲率平方已被计入。取 $\rho=r_*$ 时 $q=\int u^2=P$，恰有 $W_1(u)=2W$。一般地，
$$
 \boxed{\qquad c W\le A_\rho,\qquad A_{r_*}\le C W .\qquad}          \tag{4}
$$
确实，对 $a=r_*/\rho=q/P$，有
$$
       W_a(u)=2W+H-2P=2W+\frac{(q-P)^2}{q}.
$$
若 $1/2\le a\le2$，由比较即得。否则 $A_\rho\ge H-2P\ge P/2$。

代入 (2) 得到两个只针对同一时钟的估计
$$
          \dot A_\rho+cD\le C A_\rho,\qquad
          \dot A_\rho+c A_\rho\le C Z^{3/2}.                          \tag{5}
$$
第一式允许任意多的小零点。第二式可以对整个低计数时间段使用。

## 2　从一个时刻看向未来

以下总取 $r=r_*(t_b)$。固定 $h_0=1/100$，写 $\tau_0=\tfrac14\log(1+2h_0)$。有
$$
 \begin{aligned}
  &q(\tau)\asymp P(t_b)\ge2\pi,\qquad q(\tau)>4,\qquad 0\le\tau\le\tau_0,\\
  &\sup_{[0,\tau_0]}A_\rho+\int_0^{\tau_0} D\,d\tau
                                 \le C W(t_b).                      \tag{6}
 \end{aligned}
$$
第二行来自 (4)、(5)。第一行用 $E=\tfrac12\int k^2ds$、$L_t^2\le2E(-E_t)$，故
$$
  |L(t)-L(t_b)|\le\sqrt{t-t_b}\ E(t_b)
           \le\tfrac12\sqrt{h_0}\, L(t_b)
                     \qquad(t_b\le t\le t_b+h_0r^4) .
$$
$P\ge2\pi$ 由总绝对曲率下界得到。

[幂次估计](PowerZeros.zh.md)将 (6) 变为计数结论。以 $Z_{\rm all}$ 表示按重数计的零点数，有绝对常数 $C_0$ 使
$$
  \begin{split}
   \sup_{\tau_0/2\le\tau\le\tau_0}Z_{\rm all}
                          &\le C_0(1+W(t_b))^{8/3},\\
     \min_{\tau_0/2\le\tau\le\tau_0}Z_{\rm all}
                          &\le C_0(1+W(t_b))^{16/9}.
  \end{split}                                                         \tag{7}
$$
第二个界实际在长度至少为 $\tau_0/4$ 的一集时刻上成立。证明把四阶曲率方程改写成以空间为演化方向的方程。[时间解析性](TimeDisk.zh.md)控制曲率零点附近的四份时间数据，数据越小，[空间延拓](Sideways.zh.md)一次可以走过的距离就越长。[局部能量界](LocalZeros.zh.md)和应力三次矩分别给出两个不同的尺度。

## 3　过阈值的各时间区间不必彼此分离

正时间内 $Z_{\rm all}$ 局部有界。事实上取任意紧正时间段，多留出一段正时间以作平滑，用[窗口定理第 4 节](Defect.zh.md)的三阶界到解析半径的证明和紧性即可。$Z$ 下半连续，因为每个有限交替样本列的严格符号可保留。全为简单零点时 $Z$ 局部不变，故 $\mathcal B_K$ 中每个时刻都有零应力点。$W$ 连续。

取 $c=(2C_0)^{-9/16}/2$，固定一个充分大的 $K$，使 $C_0(1+c K^{9/16})^{16/9}<K$。若在 $\mathcal B_K$ 上 $W<c K^{9/16}$，证明此后 $W$ 有界，界可以依赖 $K$ 和初值。

- 每一分支 $(a,b)$ 上，从 $a$ 开始用 (7) 第二式，得 $b\le a+h_0r_*(a)^4$。由 (4)、(6) 得整个分支上 $W\le Cc K^{9/16}$。这个界由连续性适用于所有分支之并的闭包。
- 在上述闭包的补集上 $Z\le K$。从其每个区间的左端点取内在尺度重新计时，该点或在闭包上，或为 $t_0$。由 (5) 第二式直接向未来积分，再用 (4)，得
$$
                W(t)\le C\big(W(t_0)+1+c K^{9/16}+K^{3/2}\big).
$$
常数不受切换次数影响。此处包含有无穷多个切换时刻趋向某个正时间的情形。

最后，连续函数 $s\mapsto s+h_0r_*(s)^4$ 趋于正无穷，因此每个充分晚的时刻都能作为 (7) 第一式的终点。于是 $Z_{\rm all}$ 有界。取逆否命题得到 (1)。局部有界说明 $s_K$ 必趋于无穷。

反过来，若 $Z$ 有界，(5) 第二式在任意一个时钟上给出 $A_\rho$ 的统一上界，从而 $W$ 有界。加上刚才的终点论证即得全部等价关系。

**这里所用的两个尺度。** 对一个给定的长时间解，物理长度与 $(1+2t)^{1/4}$ 的比值记载长度增长。在过阈值切片上改用 $r_*=L/\sqrt U$ 才能辨认曲线本身的代价。如果整条曲线恰为任意重圆，无论物理半径多大，$W$ 都为零。
