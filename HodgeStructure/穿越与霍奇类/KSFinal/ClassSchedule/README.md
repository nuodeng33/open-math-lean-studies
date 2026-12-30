# 固定整虚类、指定行列式与分歧截断的代数演算

对应[固定背景的几何手证](../PolarBridge/SINGLE.md)和[整拓扑 K 类的阶段安排](../PolarBridge/INTEGRAL.md)。形式化覆盖整环内的构造、定量门槛、分歧整除和整群的最终相等。几何运算、接触界、有限覆盖和上同调仍需手证给出，未把任何实例的代数性当作 Lean 已证结论。

## 整环和两侧生成

在一个交换环中，给定秩、行列式、线丛类 $l$ 与标记“有生成代表”的谓词 $G$。[Rules](KSFinalPsBasic.lean) 列出所需条件。特别要求高扭后能写成生成类之差、Koszul 等式、去掉平凡项，以及向指定线丛和嵌入后能取生成余核。

* [untwist](KSFinalPsKoszul.lean) 由 $(1-l^k)^{d+1}=0$ 和 $l^k x$ 可写成生成类之差，推出 $x$ 本身也可如此写。
* [compress、reduced_pair](KSFinalPsPair.lean) 把两边降到秩 $d$，对初始生成对保留每边的行列式。
* [rank_base、det_base](KSFinalPsNumerics.lean) 核验预设背景的秩和行列式。
* [single、exact_eventual](KSFinalPsSingle.lean) 对每个秩零输入，一旦次数充分大，背景与指定输入相加就有一份生成代表。行列式为零的输入还能保留指定行列式。
* [exact_threshold、signed_threshold](KSFinalPsWedge.lean) 和 [projected](KSFinalPsSigned.lean) 检查两种符号共用同一线性界。投影给出的整类关系与系数非零性来自几何侧。

## 不改整数倍数的阶段安排

* [covers、past_contact](KSFinalPsBudget.lean) 同时处理固定分歧指数最终整除阶乘，与坏接触上界最终严格小于预定长度。
* [schedule_single、schedule_exact](KSFinalPsLift.lean) 分别处理半次数背景与指定行列式。
* [finite_threshold、subgroup_sandwich](KSFinalPsUniform.lean) 与 [eventual_group、eventual_iff](KSFinalPsIntegral.lean) 分开处理整群的共同起点和每个输入的个别起点。
* [integral_schedule](KSFinalPsCombine.lean) 连接上述证明。允许不同输入来自不同源环。源环与有限分歧阶一旦固定，后续阶段可任意增加。没有将整群替换成有理张成。

## 回放

在本目录运行 `python -B verify.py`，可用 `--packages` 指定数学库依赖目录。Lean 4.37.1 单线程 `--trust=0`，警告视为错误。重编十二个证明模块和一个审计模块，检查 49 个声明，允许公理仅 `propext`、`Classical.choice`、`Quot.sound`。[只读观察器](PATHS.txt) 检查 85 条证明路径，再由 `leanchecker --fresh KSFinalClassScheduleCheck` 回放。见[核验记录](verified.txt)。
