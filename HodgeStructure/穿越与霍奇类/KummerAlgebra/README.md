# 曲面输入的有理算术核验

本目录包含七份独立 Lean 文件，只导入 Std。用 Lean 4.37.1 运行

~~~text
lean --trust=0 -j1 -DwarningAsError=true FourRows.lean
lean --trust=0 -j1 -DwarningAsError=true Million.lean
lean --trust=0 -j1 -DwarningAsError=true Occupied.lean
lean --trust=0 -j1 -DwarningAsError=true Reserve.lean
lean --trust=0 -j1 -DwarningAsError=true Extraction.lean
lean --trust=0 -j1 -DwarningAsError=true Hidden.lean
lean --trust=0 -j1 -DwarningAsError=true Variance.lean
~~~

每篇末尾逐定理打印公理。合计 70 个定理，检查结果只出现 propext、Classical.choice、Quot.sound。

* [FourRows](./FourRows.lean) 从[四行标量公式](../KummerInput/88-sixth-coefficient.md)出发，计算六个有理数，核对正权和共同倍率，严格比较第六枚强度与 $149/500$，并核对两个平均值。
* [Million](./Million.lean) 把[双活动脚本](../KummerInput/98-double-rows.py)中算出的三组九个有理系数作为明确输入。用 Horner 递推同时求多项式值和导数，直接核验 $n=10^6$ 时正负号、两个严格有理界及均分后系数。区间为 $(0.4590674460,0.4590674461)$。
* [Occupied](./Occupied.lean) 在有理数上证明[已占方向的一元判据](../KummerInput/109-occupied.md)、[联合判据](../KummerInput/111-matrix.md)中一维 Schur 补和零代价方向的交叉项约束，以及[十四向费用界](../KummerInput/113-charge.md)的末条不等式。最后一项使用另一条证明。将十四项增量在同一参数上相加，先保留 $12 t^2\sum r_i(E+w_i)$ 与 $12 m t\sum(r_i-\bar r)^2$ 两个非负余项。若 $208E\tau \bar r^2<m^2(8+12\bar r^2)^2$，定理 select 给出一枚共用的正有理参数，以及一条严格正的输入项。定理 floor 给出反向必要条件。

* [Reserve](./Reserve.lean) 核对[两行强度](../KummerInput/117-reserve.md)的配方恒等式，以及[Schur 四阶矩](../KummerInput/118-schur.md)中清分母的对称幂公式、四次权矩、一次至四次间距系数非负等步骤。Weyl 特征标到这些多项式的约化仍为手证。

* [Extraction](./Extraction.lean) 证明[相对迹判据](../KummerInput/126-detect.md)的有理数值部分。给定每个正整数 d 上的乘积核上界和四次费用估计，从 $p=\gamma d^2(d^2+1)$、$q=\alpha d^2+\beta d$ 的具体两种增长率直接推出相对迹界。证明只需选一个足够大的整数 d，无需假设已取到极限。还验证了同一因子存在时的正增量公式及 $r<5$。联络的构造、乘积核上界及从共同和乐得到实际张量因子的几何论证仍为手证。

* [Hidden](./Hidden.lean) 用一次有理代入证明[第四个负坐标](../KummerInput/135-hidden.md)的标量判据和平方余项。另由[相遇图](../KummerInput/136-unit.md)的四次、八次公式推出点行取等、变换后的正交缺额及[纯费用](../KummerInput/137-pure-cost.md)的严格检测。几何等式本身作为显式假设。

* [Variance](./Variance.lean) 从[五枚投影](../KummerInput/141-variance.md)的标量公式出发，核对四组区间的四次多项式严格正，以及原 C 在指定点的两个精确界。区间参数采用 $u=u_{\max}/(1+t)$，$t\ge0$。外代数收缩和极限公式仍为手证及独立整数复算。

这些是标量、有限列表与数值代入的形式化结果。没有形式化外代数字母到全部多项式系数的提取、几何对象存在性、傅里叶变换、极化稳定性或增益判据的渐近推导，不能作霍奇猜想的端到端核验。
