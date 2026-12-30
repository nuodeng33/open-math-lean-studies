# 稳定丛和临界预算的离散推理

三份独立的 Lean 4.37.1 文件，仅导入 Std。几何手证见[导读](../KummerInput/CYCLES.md)。在本目录内逐个执行

~~~text
lean --trust=0 -j1 -DwarningAsError=true Flag.lean
lean --trust=0 -j1 -DwarningAsError=true Divisors.lean
lean --trust=0 -j1 -DwarningAsError=true Threshold.lean
~~~

共 18 个定理，文件末尾逐个打印依赖公理。检查只出现 propext、Classical.choice 和 Quot.sound 或无公理。

* [Flag](./Flag.lean) 对应[判别式下界](../KummerInput/157-power.md)。以曲面一次上同调的高度、最终严格下降、逐层上同调递推及顶层无非零截面为显式假设，证明截断位置、任意维的逐级界和 $a^{m+1}\le m C^m D^m$ 所需整数推理。代入中 $m$ 是维数减一。
* [Divisors](./Divisors.lean) 对应[双除子变换](../KummerInput/159-two-divisors.md)。从两个除子上的零一条件及各自的秩上限推出严格负度。对抽象系数递推证明第一份可能非零的奇次系数保持，并在有理标量上核验线扭的奇次幂和、二次修正及两个因式的乘法。
* [Threshold](./Threshold.lean) 对应[两个投影](../KummerInput/160-threshold.md)。任意给定可行集合、向上封闭的稠密谓词和正整数权 w。在判别式下界以及稠密点逐点可做全部充分大秩的上界这两项输入下，证明稠密有界加权检出恰当小权条件蕴含稠密有界秩与未归一化判别式检出。定理 primitive 将指数专门化到 $42/41$。

未形式化几何输入、实数渐近分析、上同调理论或极一般行列式存在性。
