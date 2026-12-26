# 长弦估计中的子弧控制和应力积分

[目录](../LongChords/README.zh.md) · [长弦原稿](../LongChords/VariationalChords.md) · [空间变分](../FreeDiscrepancy/README.zh.md)

令 $q\ge 1$，极小化 $q^2\int |u'|+\int w(u-f)^2$，写 $z=u-f$。先在任意周期参数中证明
$$
 \int_{\text{一周}}wz=0,\qquad \left|\int_x^y wz\right|\le q^2 .
$$
[`Fit.first` 和 `Fit.arc`](../../LengthGrowth/LongChords/ArcCharge.lean) 从双向变分得到测试函数的估计，然后用周期梯形函数逼近区间示性函数。零均值使原函数周期化，因此任意跨越周期端点的区间都适用。

在弧长参数中，设 $w=k^2/2+\lambda$，$\lambda\ge0$，$z$ 具有上述子弧界且是 1-Lipschitz。记 $S=\|\mathrm{stress}\|$，$F=k''+k^3/2$，$G=z^2F^2$。对每个 $x$ 取 $I=[x,x+|z(x)|/256]$。

* 若 $\int_I|F|\le S(x)/2$，则 $S$ 在 $I$ 上介于 $S(x)/2$ 与 $2S(x)$ 之间。对 $(kk')'=S^2-3k^4/4+kF$ 积分，再用子弧界，得到 $\sqrt{S(x)}|z(x)|\le20000q$。
* 另一情形下，$4096S(x)^2$ 受 $G$ 在 $I$ 上的平均值控制。[`avg_total`](../../LengthGrowth/LongChords/SlidingAverage.lean) 把这些滑动平均的全周积分控制在 $2\int G$ 以内。证明对每个固定的 $t\in[0,1]$ 考察 $x\mapsto x+t|z(x)|/256$，用导数下界和周期原函数换元。

[`Control.integral`](../../LengthGrowth/LongChords/ArcStress.lean) 合并两类点。对每个 $d>0$，
$$
 10\int S |z|\,|F|
 \le \frac5{16}\int G+
 10^5 q\left(\frac{\int S}{d}+d\int F^2\right).
$$
这里的数值只为使吸收步骤可以直接核验。该结论是固定时刻的空间估计。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ArcStressAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 52 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ArcStressAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 181 个声明，其中 141 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
