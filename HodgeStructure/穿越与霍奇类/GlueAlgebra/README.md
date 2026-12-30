# 相对群的两次有限阶下降

[Descent.lean](./Descent.lean) 把[第 176 份](../KummerInput/176-glue.md)的抽象图追踪放入 Lean 4.37.1。仅导入 Std。目录内执行

~~~text
lean --trust=0 -j1 -DwarningAsError=true Descent.lean
~~~

三个定理均不依赖公理。实际 K 群、pro 下降定理和动机幂零性没有形式化。使用时按下表代入手证提供的条件。

| Lean 名称 | 在第 176 份中的数据 |
|---|---|
| X，Y | 两边绝对零次 K 群 |
| Z，Z' | 每一层加厚的零次 K 群 |
| A，B | 原侧、分支侧的相对零次群 |
| An，Bn | 两侧的相对负一次群 |
| proKernel，proCokernel | 相对负一次核与零次余核分别沿过渡映射最终消失 |
| oneOrder | 给定整幅图后，一个共同阶数已足够判定任何绝对分支类能否提升 |
| actual | 每一层可以分别提升时，在整个底上得到指定分支值的实际提升 |
| Projection | 带号算子 P 及乘固定整数后的 cP，在各级的自然性与第一 K 群的提升条件 |
| relKernel，projected | 相对零次核沿过渡映射最终消失，在归一化核中推出 cP² 为零 |

最后将 $P^2=NP$ 代回即得原文的倍率。证明刻意分离各箭头的正合性，不依赖逆极限函子正合。层的下标从一开始使用，零号位置可重复第一层。
