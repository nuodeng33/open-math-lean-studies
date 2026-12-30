# 二幂曲面输入的精确局部判定数

见[完整推导](LAW.md)。给定 $M=2^{a+2}$，允许任意全部共轭均为 Hodge 型的四字作付费输入，相反对和删对免费。**对任意有限族的可生成字列**，如果联合拼法比各自最低价之和节省，至多有 $\max(2,a)$ 个目标已经一起表现出节省。精确最小普遍界在 $a=0,1$ 时分别为零和二，$a\ge2$ 时恰为 $a$。

## 最短的三元例

取 $M=32$，先取
$$
         (1,17,30,16),\quad(2,18,20,24),\quad(10,26,12,16).
$$
每个单独要价一，每对都要价二。三组全部使用只需要两份
$$
             (1,17,18,28),\qquad(4,10,24,26).
$$
将这两组里的 $(4,28)$ 删掉，补入 $(2,30),(12,20),(16,16)$ 即得原来十二个字。在更小的二幂次数上，如果任两份都无法节省，那么任意多份也不能节省。

[复算脚本](check_sharp.py)在 $a=1,2,3$ 上列出全部合法整数表，分别有 $3,17,627$ 张。$a=3$ 时有 $32$ 组极小三元冲突。脚本在每个指定层数只枚举到目标界再加一，不能凭它排除所有更大的极小冲突。一般上界来自下述 Lean 证明。脚本另对 $a=2,\ldots,10$ 检验折向另一支的构造。

## Lean 入口

全部入口均在 `KSFinal.Helly` 内。

* [glue](KSFinalHlGlue.lean) 从原请求的小子族可相容性逐层构造一张共同整数表。它允许任意由单点和父子等号刻画的请求。
* [locked](KSFinalHlOptimal.lean) 由最低价推导证明每个实际目标的取等条件属于上述请求。没有把一个大目标占用的曲面次数当成请求数。
* [additivity 与 small_failure](KSFinalHlRestriction.lean) 对任意合法字族给出局部与全局等价，并在不可加时推出严格节省的小见证。
* [sharp 与 exact_helly](KSFinalHlExact.lean) 构造一组真实四字达到上界，计算全体目标的最小普遍判定数。[empty_level 与 single_level](KSFinalHlEnds.lean) 补上次数四和八。

实际代数类及限定的生成过滤见[几何范围](../Surface/GEOMETRY.md)。这里的字列、相反对消去和整数最优性已在 Lean 中表达，未建立一般代数对应的最低代价。

## 回放

在本目录运行 `python -B verify.py`。依赖 [Surface](../Surface) 及其上游模块。可用 `--packages`、`--chord` 指明依赖位置。Lean 4.37.1，单线程，`--trust=0`，警告视为错误。共重编 92 个本地模块，本层十六个证明模块及一个审计模块，逐项核对 109 个声明。允许公理仅 `propext`、`Classical.choice`、`Quot.sound`。独立[观察器](PATHS.txt)核对 113 条证明路径，再用 `leanchecker --fresh KSFinalHellyCheck` 回放。见[核验记录](verified.txt)。数值小例可运行 `python -B check_sharp.py`。
