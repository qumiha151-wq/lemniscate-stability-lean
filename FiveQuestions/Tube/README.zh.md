# 由平面点集判别闭合解的孤立性

[局部整数证书](Verification.zh.md) · [周期轨道的 Lean 引理](Lean/README.md) · [全局编码](../Catalogue/README.zh.md)

## 1　问题和定理

只保留闭合自相似曲线在平面上扫过的点，丢掉起点、遍历顺序、重复次数、中心、膨胀率和转数。把每一张图放大或缩小到直径为 $1$。对某一给定图形 $C$，问是否有 $\varepsilon>0$ 使得

$$
 \sup_{x\in D}\operatorname{dist}(x,C)<\varepsilon
       \quad\Longrightarrow\quad D\text{ 与 }C\text{ 相似} . \tag{1}
$$

这里 $D$ 是任一闭合自相似图形，放置时允许任意平面刚体运动。假设只有单向靠近。特别地，没有要求在 $C$ 的不同分支上按顺序找对应点。两张图的直径都要归一，否则任意小图可以放进任一点的邻域。

定出每条曲线自己的相似中心和长度单位，令膨胀率为 $1$，旋转率为 $b$。用单位速方向角 $\theta$，$k=\theta'$，$y=(k,v,F,G)$。方程和位置恢复为
$$
 y'=f_b(y)=(v,F-k^3/2,kG-b,1-kF),\qquad
 X=e^{i\theta}(G-iF)/(1+ib). \tag{2}
$$
取非圆模板的一次支撑返回，可用最小支撑周期的任一固定正整数倍。在一个横截面上用坐标 $z\in\mathbb R^3$，记沿这次返回的截面映射为 $P_b$，转角提升为 $\Theta_b$。在模板记
$$
 D_0=D_zP_b,\qquad
 \Delta=\det D_{z,b}\big(P_b(z)-z,\ \Theta_b(z)\big). \tag{3}
$$

**定理 1（尺度和顺序都可忘掉）**　任意非圆模板均有如下性质。直径归一的闭合解单向趋近模板时，按各自真实生成元归一后的应力、半径、角速度有共同上界。重新定向后，每一段固定弧长上的解都趋近于模板上的一段，任意阶导数也趋近。可选起点依赖于这段弧。按真实生成元归一后的整条支撑轨道趋近于模板的支撑轨道。

**定理 2（排除任意长的新周期）**　假定 $D_0$ 在单位圆上的特征值至多只有一个代数单的 $+1$，也允许没有单位模特征值。则 (1) 成立当且仅当
$$
       P_b(z)=z,\quad \Theta_b(z)=\Theta_* \tag{4}
$$
在模板处为孤立根。这里 $\Theta_*$ 是所选返回的转角实值。特别地 $\Delta\ne0$ 就足够。在这个谱条件下，若 (1) 失败，则存在一条真正变化的闭合解解析弧经过模板或以它为端点。允许先合并有限个等价标记。

因此在这类谱下，出现其他图形任意贴近模板与出现连续族等价。即使逼近序列本来没有长度上界，寻找连续族也只需在**一次指定的有限返回**上进行。若 $D_0$ 没有单位模特征值，可以进一步简化。支撑解是唯一解析图 $z=z(b)$，存在连续族当且仅当 $\Theta_b(z(b))$ 在一段开区间上恒等于 $\Theta_*$。检验一个一阶导数为零还不够。

### 已核验的实例

1. 伯努利双扭线、分别有 $2,4,7,9$ 个横截二重点的四张双拐点图形、有十二个拐点的六重旋转对称嵌入图形，均满足 (1)。[整数证书](Verification.zh.md)同时检查谱及 $\Delta$。
2. 通过上述六个支撑解的各个小区间内，以转角作坐标，每个有理倍 $2\pi$ 的转角给出闭合解，每个这样的解**各自**满足 (1)。这些邻域的半径可以依赖于图形。闭合角在支撑分支上稠密，图形之间在平面点集空间仍可逐个孤立。
3. [原项目的旋转分支](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/RotatingCertificate/LocalClassification/LocalClassification.md)在非零旋转率处也给出实例，包括原始转数为 $-56$、含 $57$ 次支撑返回的一张图。那里的双曲性和转角严格单调已足以应用定理 2。在充分小的那段分支内，每个有理闭合成员各自满足 (1)。

支撑邻域中的分类见[旧稿的五个例子](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/FiveReflectedReturnClassifications/FiveLocalClassifications.md)和[六条完整轨道](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/BernoulliReturnClassification/TrappedProfiles.md)。[双扭线的旧图形定理](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/ImageRigidity/README.zh.md)要求事先按真实生成元统一缩放。下面给出从直径归一的点集到该类支撑结论的通道，以及不需要构造中心流形的短证明。

## 2　无界应力在图上留下什么

记 $S=(k^2/2)T+vN$，$A^2=\max|S|$，$R=\max|X|$。对非圆使用两个已有估计。

- [旋转衰减](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/Decay/README.zh.md)给出 $b^6 A^4\le C$。且 $A^2\ge \overline{k^2}/2\ge1/\sqrt2$，后一个不等式由 $\int kF=L,\ \int F^2=\frac12\int k^2$ 得到。
- [一致半径估计](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/HighStress/UniformRadius.md)给出 $A\to\infty$ 时 $R=O(A)$。该文以生成元模长为 $1$，此处以实部为 $1$。两种长度单位相差因子 $(1+b^2)^{1/8}\to1$，结论不变。

现在设有 $A\to\infty$ 的一列解。**只看从应力最大点出发的一小段弧**。取该点为 $s=0$，写
$$
 \tau=s/A,\quad Y=X/A,\quad Z=S/A^2,\quad w=|Z|,\quad e=Z/w.
$$
点表示对 $\tau$ 求导。由
$$
 \dot Y=T,\qquad \dot Z=-(N\otimes N)(I+bJ)Y
$$
和一致半径估计，存在固定的 $\delta>0$，在 $[0,\delta]$ 上恒有 $w\ge1/2$，$Y,Z$ 有统一 Lipschitz 界。记
$$ x=\frac{k}{\sqrt2 A\sqrt w},\quad y_1=\frac{v}{A^2w},\qquad x^4+y_1^2=1.$$
在标架 $(e,Je)$ 中 $T=(x^2,-y_1),\ N=(y_1,x^2)$。由 (2)
$$
 (\dot x,\dot y_1)=A^2\sqrt{w/2}\,(y_1,-2x^3)+O(1).
$$
四次振子的紧能量圈无平衡点。对其时间平均，$\langle x^2\rangle=\gamma>0,\ \langle y_1\rangle=\langle x^2 y_1\rangle=0$。对 $xy_1$ 求导给出 $\langle x^4\rangle=1/3$。上述每个连续光滑被积量减去其平均后，都是振子上某个光滑周期原函数的导数。乘任一统一有界且 Lipschitz 常数统一的慢系数，除以 $A^2\sqrt{w/2}$ 再作一次分部积分，积分误差在任何子区间都是 $O(A^{-2})$。这就足以对慢变量方程取极限。

抽取一致收敛子列。用相同字母表示极限，$b\to0$，故
$$
 \dot Y=\gamma e,\qquad \dot w=-\tfrac23 Y\cdot e,\qquad
 w\dot e=-\tfrac13\big(Y-(Y\cdot e)e\big).
$$
若用新时间 $d\tau/d\sigma=\sqrt w$，则
$$
 \frac{dY}{d\sigma}=\gamma\sqrt w\,e,\quad
 \frac{d(\sqrt w\,e)}{d\sigma}=-Y/3 .
$$
因此极限必含一段非恒定的椭圆弧或直线段，圆弧也包含在椭圆弧内。这里没有对远处的低应力段或整条曲线的转数作任何假设。

在 $Y$ 的尺度下，整图直径有统一上界。这一小段的非恒定极限又给直径正下界。调整到直径 $1$ 后，如果整图单向靠近某一给定的紧集，调整用的相似变换可取收敛子列，极限非退化。该紧集也必须含有上述一段弧。

**非圆自相似图形无法包含这样的弧。** 若包含，定义该直线或椭圆的二次多项式沿模板的解析参数化有无穷多个零点，故恒为零。直线不支持正则闭合浸入，椭圆上的闭合浸入曲率同号。为说明后者只能给圆，取定向使 $k\ge0$，写 $\mu=\overline{k^2}$。则
$$
 \mu^{3/2}\le\overline{k^3}=2\overline F\le\sqrt{2\mu},\qquad
 1=\overline{kF}\le\mu/\sqrt2 .
$$
两式取等，$k$ 恒定。故无界应力被排除。圆形测试图也不能单向趋近非圆模板，理由相同。

## 3　从点集恢复支撑轨道

现在 $A,b$ 有界，因而 $k,v$ 有界，$R$ 也有界。否则在最远点 $|F|=R$，由 $F'=kG-b$ 知 $|F'|\le C(1+R)$，于是固定长的一段弧上 $F$ 同号且 $|F|\ge R/2$。积分 $v'=F-k^3/2$ 与 $v$ 有界矛盾。曲率有界使单位切向在一小段固定弧长上偏转小于 $\pi/3$，给出直径正下界。因此在两种归一之间所用相似变换可取非退化极限。

任取一列标记点。抽取参数、标架和初值收敛子列，由 (2) 得到在每个固定弧长区间上光滑收敛的完整极限。换回模板尺度后，这是一条全在模板图像内的解析单位速浸入。把模板分成有限条紧的单射正则弧，极限曲线在某个开区间落在其中一条上（闭原像有限覆盖一个区间）。局部逆和单位速度表明它与模板只差弧长平移及可能的反向。解析延拓使这在整条实轴上成立。自交处不能任意换支。

在固定平面尺度下，非圆解的相似生成元唯一。两个生成元之差处处切向。若实膨胀系数之差非零，考察相对于差场中心的最远点，切向性即矛盾。非零平移场不能处处切向，纯旋转场处处切向则半径恒定。故极限的生成元也恢复为模板的生成元。反射平面时旋转率随之变号。

由标记点任意，整条支撑轨道必在模板和其反向轨道的任意小邻域内。在 (2) 中反向取 $(-k,v,-F,-G)$。两条周期轨道或重合或互不相交，后者由紧性有正间距。利用测试轨道的连通性选定整条轨道的方向。反向的包含关系由在任一标记点起走满模板的一段支撑周期得到。定理 1 得证。

## 4　为什么再多圈也不会漏掉根

先在模板的最小支撑轨道上取光滑管状坐标。沿轨道的相位导数为正，在足够小的管内对足够近的 $b$ 仍有正下界。局部截面可作相位原点。故留在管内的任何闭合支撑轨道有一列周期性截点，取每 $d$ 个截点中的一个仍是周期列。在 (3) 选择了 $d$ 倍返回时，用这列点，满足
$$
                z_{j+1}=P_b(z_j).
$$
只须证明这列点恒定。这里 $d$ 由模板预先指定，周期列的长度任意。

设 $D_0$ 满足定理 2 的假设。按稳定、中心、不稳定子空间分解 $h_j=z_{j+1}-z_j$，三个分量的大小记为 $s_j,|c_j|,u_j$，其中 $c_j$ 保留符号。中心不存在时取 $c_j=0$。用适配范数，使稳定方向正向和不稳定方向反向都严格收缩。这样的范数可由在各自收缩方向对 $\lambda^{-i}\|D^i v\|$ 取上确界得到，$\lambda$ 取在谱半径和 $1$ 之间，反向使用逆矩阵。记 $m_j=\max(s_j,|c_j|,u_j)$。

取充分小的固定 $\eta\in(0,1)$，再缩小邻域。将映射在相邻两点的差写成导数的积分，正向得到
$$
 \begin{aligned}
 u_{j+1}&\ge (1+3\eta)u_j-\eta m_j,\\
 s_{j+1}&\le s_j+\eta m_j,\qquad
 |c_{j+1}-c_j|\le\eta m_j .
 \end{aligned} \tag{5}
$$
逆映射也满足 (5)，下标 $j+1$ 改为 $j-1$，$s,u$ 互换。这里中心乘子等于 $+1$ 很重要。

若某处 $m_j=u_j>0$，下一步仍由不稳定分量主导，且该分量严格增加，违反周期性。反向同样排除 $m_j=s_j>0$。于是 $m_j=|c_j|$。某处 $c_j$ 严格为正或严格为负时，它向前一直保持这个符号；但 $c_j$ 是一个固定线性坐标的相邻差，一周期求和必为零。故 $h_j=0$。这个论证对恰好退化到零的分量也成立。[Lean 核验](Lean/NoSubharmonics.lean)允许任意有限指标集和两个步进映射。

现在任何候选都是所选返回的不动点。闭合要求 $\Theta_b/2\pi$ 为有理数。若一列图的相应既约分母趋于无穷，每张图都在该阶循环旋转群下不变。从一个不在相似中心的极限点出发，整圈等分点都在测试图中。由第 3 节的非退化尺度极限，模板必含一整个圆，矛盾。因此角度趋近 $\Theta_*$ 时只能最终等于 $\Theta_*$。若 (4) 孤立，就得到 (1)。

反之，所有邻近的 (4) 的根都可以用同一有限次返回闭合。它们的图形随参数连续趋近模板。一个固定图形只有有限个这样的近邻标记，因为生成元已定，原始遍历上的局部截面交点是横截的，方向和镜像选择也有限。故 (1) 推出孤立性。若根不孤立，(4) 是局部实解析等式，实解析曲线选择给出趋向模板的非恒定解析弧。去掉等价标记后仍产生真正变化的图形。更具体地，可取附近唯一的初始截面点，等价来自方向反转或平面反射产生的有限种重新标记。缩短弧后剔除重叠的分支即可。也可用[原解析族论证](https://github.com/qumiha151-wq/lemniscate-stability-lean/tree/adfbed91e99124b83e352867f91a20624209198d/OpenProblems/SolitonClassification/Research/Families)的有限解析分块。定理 2 得证。

**边界。** 若有非实单位乘子对，(5) 中中心的符号论证失效。即使所有给定有限周期的问题都只有孤立根，此处也没有排除周期趋于无穷的逼近。若全导数退化，也须进一步检查等角度零集。本篇没有把未知谱或未知秩的解当成已核验的实例。
