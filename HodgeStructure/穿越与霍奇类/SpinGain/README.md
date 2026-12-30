# K3 曲面与环面的混合映射如何越过五枚负轴

研究手证及有限算术核验。本文研究给定光滑中心处一份实际稳定丛能够同时实现的混合映射。假设所引[主册 537](../537-从一份稳定丛沿二十个转动方向抵达极一般点.md)、[主册 605](../605-低秩旁因子在全部切片上仍只留中次.md)、[曲面输入](../KummerInput/05-mobile.md)等几何手证成立。完整代数几何与分析论证尚未经 Lean 端到端验证。

## 结论

取高斯 Kummer 模型中的 K3 曲面 X、其一枚光滑匹配极化及[主册 520](../520-把一千零二十四行有理矩阵放在真实的复乘中心.md)的 $A=E_{\rm i}^{512}$、Clifford 表 Q。把正三方向的共同倍率归一为一。[记号说明](./notation.md)给出混合映射和负向总迹的定义。

| 构造 | 保持全额的负轴数 | 其余负轴的统一系数 | 十九轴总迹 |
|---|---:|---:|---:|
| [78](./78-exact-rank-five-boundary.md) | 4 | $1/15$ | $5$ |
| [87](./87-explicit-sixth.md) | 5 | $436436/14000000$ | $5.436436$ |
| [89](./89-total-trace.md) | 3 | $2459067/16000000$ | $5.459067$ |
| [90](./90-exact-five.md) | 5 | $459067/14000000$ | $5.459067$ |

每行是一个分别存在的零一陈稳定超全纯向量丛，可以各自再取全十九方向均匀分配的另一份实现。第 87 份的均匀系数为 $1359109/4750000$，第 89、90 份均为 $5459067/19000000$。两种后续构造保留精确同步的负面维数不同。没有一行达到十九个负方向都与正方向同倍率。满秩混合项也不单独给出全周期域上的代数对应。

## 证明顺序

1. [77](./77-reflections-at-fixed-polarization.md)使三次真实曲面核反射准确回到原先的 Kähler 中心。[78](./78-exact-rank-five-boundary.md)用这一点在固定中心取到秩五投影的有限有理平均。这里的上界只适用于由单个八轴稳定输入经等距和正权装配得到的指定族。
2. [79](./79-crossed-Fourier.md)在同一 X 上将两个环面块相乘。[80](./80-crossed-coefficients.md)给出交叉线卷积的全系数及曲面核提取。[81](./81-beyond-five.md)把额外负方向装配至有理大表。关键变化出现于相乘时，两条曲面二次行的乘积变成曲面点行，经两次变换后重新进入混合二式。
3. [85](./85-two-rows.md)将八向输入重建为两组都有线过滤的普通扩张。[86](./86-powers-wit.md)在每一份有限张量幂上同时验证交换推前前后的集中性。[87](./87-explicit-sixth.md)取具体整数参数并在严格不等式的有理邻域中实现第六枚的正下界。
4. [88](./88-two-active-sides.md)将 X 同时用于两组，允许右侧转过任意小的非零角。[89](./89-total-trace.md)在转角为零的形式位置计算严格裕量，再在其开邻域选满足全参数集中性的实际位置。没有假定零角处的形式计算来自稳定丛。

5. [90](./90-exact-five.md)增加固定曲面点上的辅助位置，沿两对位置之间旋转。临界值与 89 相同，五枚负轴都能保留。这里另用[交错变换的标记恒等式](../KummerInput/42-all-columns.md)和[一般切片的平行端态论证](../KummerInput/slice-holonomy.md)。

编号保留研究条目的原顺序。上列推导不依赖中间未收录的编号。

## 几何输入

* [主册 588](../588-两张隐藏曲面给出八方向纯陈表.md)、[591](../591-把八列送到八个方向的整张旋量表.md)、[606](../606-第二份八方向稳定丛只用一次扩张.md)固定八向归一和交错积分。[561](../561-一张秩二十四的稳定丛同时匹配七个方向.md)、[590](../590-七类顶点在一组坐标内同时承担八列.md)、[613](../613-六十四组分次同时落入一个稳定丛.md)给出稳定倾斜与纯曲面辅助项。
* 曲面输入 [02](../KummerInput/02-transform.md)、[05](../KummerInput/05-mobile.md)、[07](../KummerInput/07-prime.md)、[08](../KummerInput/08-eight.md)、[53](../KummerInput/53-actual-reflection.md)、[54](../KummerInput/54-exact-eight.md)用于曲面核、平移后的稳定项选择与标记。
* [三秩核](../KummerInput/kummer-three-kernel.md)、[七向](../KummerInput/kummer-three-seven.md)、[六秩全扩张](../KummerInput/kummer-three-six.md)、[七十二次商](../KummerInput/kummer-seventy-two.md)、[Kummer 八向](../KummerInput/kummer-three-eight.md)用于显式端点和线过滤。另用曲面输入 [69](../KummerInput/69-two-fifths.md)、[70](../KummerInput/70-all-centres.md)、[72](../KummerInput/72-four-kummer-tilt.md)的具体坐标与切片单性。
* 曲面输入 [86](../KummerInput/86-six-sign-kernel.md)、[87](../KummerInput/87-lift-at-six-over-twenty-nine.md)、[89](../KummerInput/89-explicit-gain.md)给出六点符号、秩二核及有理配平。[93](../KummerInput/93-thirteen-additions.md)只用前两节的有理共轭平均，独立于其后的迭代应用。

## 有限复核

在本目录运行 Python 3.10 或更新版。只用标准库，不启用优化模式。

```text
python -B check.py
```

[入口](./check.py)逐项运行以下计算。所有判定都用整数和有理数。

| 脚本 | 核验内容 |
|---|---|
| [grow8_all_terms.py](./grow8_all_terms.py) | 第 80 份常数项、全部二式及导数符号 |
| [two-rows-exact-filter.py](./two-rows-exact-filter.py) | 第 85 份四个秩、斜率，第 86 份 64 个行列式与 32 个非零响应 |
| [grow8power-cert.py](./grow8power-cert.py) | 第 87 份百万重幂的全部零次和二式系数，以及 $0.436436$ 严格比较 |
| [two-rows-doubled-cert.py](./two-rows-doubled-cert.py) | 第 88 份 96 个活跃有理函数非常数，第 89 份全系数及 $0.459067$ 严格比较 |
| [slot-axes.py](./slot-axes.py) | 第 90 份 108 条标记恒等式 |
| [independent.py](./independent.py) | 从原始顶点用有序元组重新积分，以逐对删字代替位掩码符号，独立重算两组幂的零次、全部二式和严格比较 |

前五份脚本使用 [sg_exterior.py](./sg_exterior.py) 的位掩码外代数，幂计算另用 [sg_power.py](./sg_power.py)。最后一份不导入这两个模块。百万重幂的计算只需要四阶有限展开，因一块环面只有十六个实一次字母，纯表的最低非常数次数为四。几何实现中的稠密选择用有限交和开性证明，脚本没有枚举实际百万套等源，也不检验稳定性、超全纯性或代数性。
