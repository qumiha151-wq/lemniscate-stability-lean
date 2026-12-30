# 弯曲能坐标收缩时，哪些测试仍可使用

[相位证明](ZeroStress.zh.md) · [方向测试](DirectionalTests.zh.md)

设 $g$ 是旧圆到新圆的一次非降收缩，提升满足
$$
          g(x+m)=g(x)+m_1,\qquad 0\le g'\le1,\qquad
          \Delta=m-m_1,\qquad d\ell=(1-g')\,dx.
$$
取 $0\le l\le\Lambda,\ \operatorname{Lip}l\le 1/h$。令
$$
       l_1(y)=\inf_z\{l(z)+\operatorname{dist}(y,g(z))/h\}.
$$
则 $l_1$ 满足同一界且 $l_1\circ g\le l$。任何新圆上 $\mathcal A(l_1)$ 的方向测试 $p$ 都拉回旧圆上 $\mathcal A(l)$ 的测试 $p\circ g$。本篇证明在 $h$ 足够小、$\Delta\le h$ 时，
$$
 \begin{split}
     \int B(l_1)\,dy
       &\le \int B(l)\,dx-\int
            B\left(\max_{\operatorname{dist}(x,z)\le (3\Lambda+2)h}
                                   l(z)\right)\,d\ell(x),\\
           h^2\int (l_1')^2dy&\le h^2\int(l')^2 dx+\Delta.              \tag{1}
 \end{split}
$$
$B$ 可以是任意连续非负递减函数。假定圆长有固定正下界，$h$ 小到所用邻域可直接在直线上读出。没有要求 $g$ 严格递增。

## 1　第一项的分层比较

固定 $0<a\le\Lambda$，设 $D=\{l<a\}$，$D_1=\{l_1<a\}$。对 $z\in D$ 取半径 $r_z=h(a-l(z))$。旧圆上以 $z$ 为心、半径 $r_z$ 的开区间的并恰为 $D$，新圆上用 $g(z)$ 替换中心后并集为 $D_1$。

若 $D$ 为全圆，$D_1$ 也是全圆，长度减少 $\Delta$。若为空显然。对其余情况分连通分支。将一个分支提升为 $(u,v)$，并同时在实轴上提升 $g$。所有来自该分支的新区间的总并长至多为
$$
      \sup_{z,w\in(u,v)}\big\{g(z)-g(w)+r_z+r_w\big\}\le v-u.
$$
最后一步若 $z\ge w$ 用 $g(z)-g(w)\le z-w$，若 $z<w$ 用 $g(z)-g(w)\le0$ 和 $2r_z,2r_w\le v-u$。

还可从 $v-u$ 中扣掉区间
$$
          J=(u+(3\Lambda+2)h,\ v-(3\Lambda+2)h)
$$
上的 $\ell$ 质量。只需考察 $J$ 非空的情况。若 $[w,z]$ 覆盖 $J$，在 $g(z)-g(w)$ 的差中就已经扣掉这个量。若 $w<z$ 而没有覆盖，则 $z+r_z\le v-h$ 或 $w-r_w\ge u+h$，用 $\ell(J)\le\Delta\le h$ 即可。若 $z\le w$，由半径上界 $r_z+r_w\le2\Lambda h$ 也有足够余量。投回圆和合并不同分支都只会减少并长。

因此 $|D_1|\le |D|-\ell\{x:\max_{\operatorname{dist}(x,z)\le (3\Lambda+2)h}l(z)<a\}$。对非负 Stieltjes 测度 $-dB(a)$ 积分，并计入常值 $B(\Lambda)$ 对长度损失的贡献，就得到 (1) 第一式。

## 2　导数费用

写 $u=l_1\circ g$，$H=1/h$。总有接触点，因为 $l$ 的最小点必为接触点。在 $u=l$ 上几乎处处有 $u'=l'$，而 $|u'|\le H g'$。因此该处
$$
                (l_1'(g))^2g'\le (l')^2+H^2(1-g')
$$
几乎处处成立，$g'=0$ 时左边取零。复合的导数公式在 $g'>0$ 的集合上由换元得到。

在 $u<l$ 的任一分支 $(a,b)$ 上，$u$ 是从两个端点以斜率 $H$ 在新坐标中向上延长后取小者。事实上若下确界在 $z$ 达到，则 $l_1(g(z))=l(z)$，否则可由三角不等式进一步降低。故起作用的中心在分支外，沿圆周任一路径进入该分支都要经过一个端点。此论证也允许 $g$ 有常值段。

于是存在中间点 $w$，令 $\sigma=1$ 在 $w$ 左边、$\sigma=-1$ 在右边，有 $u'=H\sigma g'$ 几乎处处。单侧区间可以为空。由端点接触，
$$
     \int_a^b\sigma(l'-u')\,dx=2(l(w)-u(w))\ge0.
$$
从而
$$
  \int_a^b(l')^2dx\ge 2H\int_a^b\sigma l'\,dx-H^2(b-a)
        \ge H^2\int_a^b g'\,dx - H^2\ell((a,b)).
$$
左侧第一步只用了平方非负。注意 $\int_a^b (l_1'(g))^2g'\,dx\le H^2\int_a^b g'\,dx$。求和再换元即得 (1) 第二式。证明不依赖接触分支的个数。
