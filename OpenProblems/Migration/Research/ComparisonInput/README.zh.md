# 与真实末态逐点相等的参考运动

[`realized_input`](../../Migration/Carrier/Comparison/ComparisonInput.lean) 从一条满足慢方程的正则简单相位出发，选取离开分支和足够小的指定投影，得到[同一族真实轨道](../LinkedHistories/README.zh.md)的初始嵌入性、长度极限和接续数据。假设单周期末态有光滑正则的向前自由流 $Z$，则下面的参考曲线在接续点与真实解逐点相等。

## 两种位置修正

令 $R_N$ 是未平移参考曲线，$X_N$ 是已构造的真实运动。置

$$
V_N(x)=X_N(0,x)-R_N(0,x),\qquad
Y_N(t,x)=R_N(t,x)+V_N(x).
$$

[`Linked.remaining`](../../Migration/Carrier/Comparison/ExactAlignment.lean) 证明 $V_N$ 一致有界，且 $\partial_x V_N$ 的九阶加权傅里叶范数为 $O(1/N)$。`shifted_start` 给出 $Y_N(0)=X_N(0)$。`Linked.inputs` 也覆盖手稿中只保留慢修正 $U$ 的选择，其初始差在十阶空间范数中为 $O(1/N)$。

## 固定时间段上的结论

[`fourth_add` 与 `shifted_prepared`](../../Migration/Carrier/Comparison/ShiftedReference.lean) 证明位置修正通过一到四阶导数进入方程，时间导数不变。因此两种选择都满足 `Input` 的估计。

* 曲线闭合，参数速度有统一正下界。
* 斜率、时间导数和混合导数有统一的六阶空间界。混合导数在起点取右导数。
* 四阶主系数的差、向量误差和原法向误差的六阶傅里叶范数为 $O(1/N)$。法向误差还满足统一的空间 Hölder 估计。

位置修正一次选定，随后可取任意固定的有限时间段。结论以单周期向前解为条件。这里完成了比较用的参考运动，还需证明精确流的稳定延拓。

## 接续证明

[常系数四阶方程的精确求解](../ConstantInverse/README.zh.md)证明长周期上的零初值解、精确四阶估计和低阶导数增益。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Comparison.ComparisonInputAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 767 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Comparison/ComparisonInputAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Comparison` 中 387 个声明，其中 272 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
