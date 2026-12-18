# 从曲率和位置直接读出两个标准例子的参数

[圆的所有遍历](../../SolitonClassification/Extensions/CircleCodes.lean) · [双扭线的方向和覆盖次数](../../SolitonClassification/Extensions/BernoulliCodes.lean) · [与平面坐标的对应](../../SolitonClassification/Extensions/Examples.lean) · [核验记录](verification.json)

这组定理把[分类稿第 9 节](../Analytic/Analytic.tex)中的两个算例接到一般分类定理。膨胀率归一化为一，保留方向和重复次数时，依次记录长度、旋转率、起点曲率、切向速度和法向速度。

## 圆

设输入圆的有向曲率为常数 $k\ne0$，共绕行 $m$ 次。令 $K$ 与 $k$ 同号且 $K^4=2$，则唯一的五元组为

$$
  \left(\frac{2\pi m}{|K|},0,K,0,-\frac{K^3}2\right).
$$

删去第一项后，方向的正负仍可区分。把反向和镜像视为相同图像后，按字典序取最小值会选 $K=-\sqrt{\sqrt 2}$，与 $m$ 无关。反过来，平衡态的所有合法编号都来自这些圆。证明最短周期时只使用闭合曲线总曲率是 $2\pi$ 的整数倍。

## 伯努利双扭线

设 $L_0$ 是下列曲线的单周长度，$d=\sqrt{\sqrt{15/2}}$。

$$
X(\theta)=\frac{\cos\theta}{1+\sin^2\theta}(1,\sin\theta).
$$

唯一的有向单周编号为 $(dL_0,0,3/d,0,-d)$。选另一个起点、逆向遍历或在平面中取镜像，得到的四元组始终是 $(0,3/d,0,-d)$。覆盖 $m$ 次只将第一项乘以 $m$，能量 $L\int k^2\,ds$ 变为 $36\pi m^2$。

早先的弧长构造从交点开始。这里用 $s=\operatorname{arc}(\theta+\pi/2)$ 把它与上式逐点对应，再对四种方向分别找出曲率的最大点。曲率达到最大值时切向速度必为零，法向速度也已确定，因此自交不会引入额外编号。

## 复算

在 SolitonClassification 目录下运行

```sh
lake build SolitonClassification.Extensions.ExampleAudit
```

Lean 4.33.1 共涉及 542 个项目模块。四个新增模块经编译检查，已有依赖按源码、编译产物和直接导入的散列值核对。此入口在新导入的命名空间内检查 83 个声明，其中 67 个定理，仅允许三项标准公理。
