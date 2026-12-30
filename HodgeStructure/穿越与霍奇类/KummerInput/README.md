# Kummer 曲面的真实输入与交错积分

这里回答一个具体问题。在同一张光滑 Kummer 曲面、同一匹配极化上，已有五个负方向满额时，能否再让一个原本读数为零的负方向严格为正？几何手证给出肯定构造。它利用一份三秩核的特殊纤维和一份秩二反射核，把三阶陈特征送入二阶混合项。

**范围。** 这是工作笔记和精确算术复算包。几何部分仍须独立审阅，未作端到端 Lean 验证。满额指除去共同的正倍率和符号之后，与标准 Clifford 表完全一致。只证明混合映射在指定方向上的数值，不将非零等同于满额，也未据此得到极一般 K3 的本原行列式或霍奇猜想。

## 先读哪些

1. [89　定量结果](./89-explicit-gain.md) 给出本目录四行构造的有理下界。第六负向可取 $149/500$。保留五枚满额时，其余十四枚可同时各取 $149/7000$。另取全负面平均，可给十九枚统一 $2649/9500$。这两次平均得到的丛允许不同。
2. [95　独立复算](./95-power-audit.md) 检验相邻 [SpinGain 85](../SpinGain/85-two-rows.md) 的交错符号和 [SpinGain 87](../SpinGain/87-explicit-sixth.md) 的百万次幂。后者给较强起点 $436436/10^6$。两组编号独立，跨目录时以下标明目录名。
3. [92　增加一枚空方向](./92-free-axis.md) 和 [93　十三次严格提高](./93-thirteen-additions.md) 说明具备一个指定第六向后，怎样用有限次真实变换再使总迹严格增大。没有给出十三步净增量的统一正常数。[93 前两节](./93-thirteen-additions.md) 的有理配平也能用于 [SpinGain 89](../SpinGain/89-total-trace.md) 的不同活动面。

4. [99　四个输入位置的独立检验](./99-four-slots.md) 复核 [SpinGain 90](../SpinGain/90-exact-five.md) 的双活动输入，给出不使用单独一维反射的平均法，因而可从第六向 $459067/10^6$ 开始上述十三次提高。在此前提下，十九个负向的总迹可严格超过 $5.459067$，没有给幅度更大的统一数值。

## 几何依赖和阅读次序

* [三秩核](./kummer-three-kernel.md) 由两条线间的一次上同调构造，证明下降稳定以及同一极化下的全部切片控制。[二点理想表示](./kummer-three-seven.md) 解释一次 Fourier 变换，[六秩全扩张](./kummer-three-six.md) 给出变换后真实过滤和所有稳定直和项。[交换迹](./kummer-three-eight.md) 用三挠平移与反演得到七十二秩直像中的三秩外积。[两步线过滤](./kummer-seventy-two.md) 给出每个三秩旁因子的线子丛与商。
* [05　平移后取稳定项](./05-mobile.md) 只允许改变纯曲面点因子。[切片和乐](./slice-holonomy.md) 说明在一般基点取一份稳定分量为何保留每秩陈表。[02　变换公式](./02-transform.md)、[53　实际局部自由核](./53-actual-reflection.md)、[54　精确抵消每秩首类](./54-exact-eight.md) 支持实际曲面变换。[07　有理标记](./07-prime.md) 与 [08　有理小模](./08-eight.md) 用于相邻目录的起始标架。
* [69　四行输入](./69-two-fifths.md) 统一符号。[70　线过滤](./70-all-centres.md) 列出全部指数矩阵。任意次数的例外项按 [87 第二节](./87-lift-at-six-over-twenty-nine.md) 开头的吹起计算处理，该计算只用线的上同调。[42　交错算子](./42-all-columns.md) 及 [72　实际倾斜](./72-four-kummer-tilt.md) 处理同步条件和稳定性。
* [86　六点标记的秩二核](./86-six-sign-kernel.md) 专门核对固定度量下的稳定性，使前向提取无需引入另一个高秩曲面因子。[87　选定有理位置](./87-lift-at-six-over-twenty-nine.md) 给出所有参数的集中性。[88　新列与偏差](./88-sixth-coefficient.md) 计算完整二式并消去八枚旧轴共有的偏差。[89](./89-explicit-gain.md) 作有理分块和正权装配。
* [SpinGain 77](../SpinGain/77-reflections-at-fixed-polarization.md) 负责回到同一极化的三次反射，[SpinGain 79](../SpinGain/79-crossed-Fourier.md) 与 [80](../SpinGain/80-crossed-coefficients.md) 负责实际卷积与提取，[81](../SpinGain/81-beyond-five.md) 负责三正六负有理分解。它们在装配时只用本目录的 02、05、07、08、53、54 等基础结果。

上级目录中，主要背景为[完整有理表](../520-把一千零二十四行有理矩阵放在真实的复乘中心.md)、[同步能量判据](../537-从一份稳定丛沿二十个转动方向抵达极一般点.md)、[线形变](../568-从一个不可约的一次形变直接得到稳定丛.md)、[任意大秩的曲面辅助丛](../590-七类顶点在一组坐标内同时承担八列.md)、[调和投影](../605-低秩旁因子在全部切片上仍只留中次.md)、[八方向陈表](../606-第二份八方向稳定丛只用一次扩张.md) 和[分次的斜率比较](../613-六十四组分次同时落入一个稳定丛.md)。

## 复算

保留与上级目录的 [nine_input.py](../nine_input.py)、[eight-mixed.py](../eight-mixed.py) 的相对位置。在本目录使用 Python 3.11 或更新版本，只需标准库并保留断言。依次执行

~~~text
python 67-line-indices.py
python 68-four-active.py
python 71-nine-target.py
python 85-sharp-four.py
python 95-square-sign.py
python 94-million-check.py
python 98-double-rows.py
~~~

[66](./66-aperture.py) 读取上级脚本的精确外代数输入。[67](./67-line-indices.py) 检验 $2(148+36)\cdot36$ 个行列式非零。[68](./68-four-active.py) 在 $45^2$ 个角度组合上检验 166 个非空真源闭集。[71](./71-nine-target.py) 逐个外代数单项验证标记关系。[85](./85-sharp-four.py) 另检验本包选定的角、六点条件、混合项和严格有理下界，直接显示约 $0.298129331$。[95](./95-square-sign.py) 不作两行换位，在 24 个外代数字母上独立检查双侧输入。[94](./94-million-check.py) 在 32 个实一次字母上核对全部二式并比较平方有理数。[98](./98-double-rows.py) 复算双活动的全部二式与转角为零时的 166 个乘积图闭集。小数只作显示。脚本不检查稳定性、几何对象存在性或公理依赖。
