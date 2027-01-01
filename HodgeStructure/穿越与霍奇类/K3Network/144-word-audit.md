# 逐词取最小分母的 Lean 核验范围

[第 139 份](./139-reflection-price.md)与[第 141 份](./141-adaptive-reflection.md)分别抽出一层整数证明，两份都用 Lean 4.37.1 的空目录编译及内核回放。此处仅说明已形式化的环节。没有把几何输入和正交群约化误计为已经核验的 Lean 字句。

## 一　共同的张量输出

[WordPrice.lean](./WordPrice.lean) 对一张齐次张量表逐项使用有限和与有限积，允许有限字母表中有不参与选择的额外字母。在每份矩阵只有一行可能需要分母、不同候选的特殊行互异、且作用在给定输入上输出完全相同时，证明每个输出基词可取出现次数最少的相应字母，用 $\lfloor k/r\rfloor$ 次单行分母清除所有系数。

[WordLayer.lean](./WordLayer.lean) 给出具体的单位阵减单行矩阵，普遍在一份交换环的子环内核算。局部检测使用到整环的剩余同态，某单系数 $y$ 满足 $\pi^e y$ 为剩余非零的元素时，给出该系数重复乘积及补档单位系数的精确分母下界。[WordSharp.lean](./WordSharp.lean) 将上下界在这些输入下接成一个充要条件，另检验从有极点的项扣除整项不能降低其代价。

[公理列表](./WordAudit.lean)、[引用路径](./WORD-PATHS.txt)、[构建脚本](./word-replay.py)、[核验记录](./WORD-VERIFIED.txt)。四个本地模块、十一项声明、十条实际引用路径，均通过。

## 二　有限套方案同受一枚词约束

[WordChoice.lean](./WordChoice.lean) 的下界允许有负代价的行。只要求对每一份方案选一枚字母，在该份行损失至少为 $q$，且同一字母在**所有其它份**代价非负。构造一枚按位置取模的共同词，对任意 $b$ 份同时给出 $\lfloor k/b\rfloor q$ 下界。这里允许选出的字母重复。上界另用一组不同的特殊行，按最少出现次数给出反向不等式。最后一个定理合并二者，给出这组方案自身的准确阈值。

[公理列表](./ChoiceAudit.lean)、[引用路径](./CHOICE-PATHS.txt)、[构建脚本](./choice-replay.py)、[核验记录](./CHOICE-VERIFIED.txt)。三个本地模块、八项声明、七条实际引用路径，均通过。本包与上包共用 WordPrice 模块，不能把重复声明当成新增的定理。

两份脚本均以 `--trust=0 -j1 -DwarningAsError=true` 编译工作模块，核对依赖提交、无占位符与公理只依赖标准三项的子集，再运行独立证明项路径检查及 `leanchecker --fresh`。依赖库用固定版本已经编译的产物。

```text
python word-replay.py --packages <.lake/packages>
python choice-replay.py --packages <.lake/packages>
```

仍属手证的内容包括反射共同作用、整格中的最小范数基、第一层行列式同余与实际测试张量的存在、奇素数处两份标架的延拓、每个槽的正交相容性、二进例外、K3 极化与代数循环构造。
