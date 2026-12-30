# 文献对照与适用范围

本目录考察已给代数输入可否统一恢复，不主张以下表示论工具的首创性。

## 代数对应的起点

* [van Geemen 的全偶 Clifford 及旋量模型](https://arxiv.org/abs/math/9903146)给出所用的经典构造。这里在本原秩二十一的有理二次型上另写出分裂和右矩阵单位，便于直接追踪全偶实现与等源因子。
* [André，1996，第 34–35 页](https://www.numdam.org/article/PMIHES_1996__83__5_0.pdf#page=32)处理 Kuga–Satake 的 motivated 对应。这并未让本目录所需的代数输入自动存在。
* [OpenAI，2026 年 9 月 10 日，条件归约的联合 Hodge 群论证](https://raw.githubusercontent.com/openai/math/main/preprints/A-Conditional-Reduction-for-Algebraic-Kuga-Satake-Correspondences-September-10-2026/build/sections/generic.tex)已考虑满正交 Hodge 群下，向任意阿贝尔簇的二次上同调给出一份非零代数映射。本目录[任意伙伴推论](OTHER-ABELIAN.md)中的 $a=1,b=2$ 已由该论证覆盖。其余奇数槽证明继续使用该文关于联合群和旋量权宽的步骤。公开预印本还处理从很一般点到整支的特化，本目录未重复证明该步骤。
* [同年 9 月 30 日 K3 二次型轨迹预印本](https://raw.githubusercontent.com/openai/math/main/preprints/Algebraic-Kuga-Satake-correspondences-and-Hodge-conjectures-on-a-K3-quadratic-locus-September-30-2026/build/paper.tex)明确把标准张量取为 $x\mapsto v x u$，并讨论奇秩下已经有该对应时的后果。[Floccari 定理 3.5](https://arxiv.org/pdf/2501.02315#page=8)在已知 Kuga–Satake 对应代数的前提下，把 K3 与相关阿贝尔簇的所有幂问题互相联系。两者的应用都需区分已知内部投影与已知外部映射。

## 不变量、例外类和判据

* [Milne，第 1 节 a、b](https://www.jmilne.org/math/articles/tcav2.pdf#page=3)用所有幂上的类的稳定群刻画 Lefschetz 群、Mumford–Tate 群和中间的代数稳定群。本目录采用从额外张量缩小稳定子的基本思想。此处在奇数秩上用成对共轭、换轴和奇数交集的交换子写出证明。可能有更一般的经典极大子代数分类适用。
* [Lehrer–Zhang 的辛及正交不变量论](https://arxiv.org/abs/1207.5889)和[特殊正交群版本](https://arxiv.org/abs/1612.03998)分别承担内部判据中排除全辛稳定子、外部回取中缩并至行列式的工作。此二处是数学文献输入。
* [Moonen–Zarhin 关于 Weil 类的讨论](https://arxiv.org/abs/alg-geom/9612017)及[低维 Hodge 类分类](https://arxiv.org/abs/math/9901113)说明如何判断例外性。后者处理的维数至多为五，不能据此断言 $512$ 维旋因子上已存在额外代数张量。
* [Varesco 的 K3 幂论文](https://arxiv.org/abs/2203.09778)研究行列式及一般 Picard 数十六家族的条件归约，[Hodge 相似性论文](https://arxiv.org/abs/2304.02519)讨论 Kuga–Satake 的函子性与相似性。[Markman 定理 1.5.1 及推论 1.6.1](https://arxiv.org/pdf/2502.03415#page=9)处理判别式 $-1$ 的 Weil 型六维阿贝尔簇及四维情形。这些结论各有明确维数或代数输入要求。

## 独立核对的对象

[内部检验](INTERNAL.md)允许在任意幂提供任意一份超出配对空间的旋不变代数张量。[外部检验](EXTERNAL.md)只假设某个规定的奇数个原始槽上存在非零真混合输入。上列检索中没有确认覆盖全部这两条表述的逐字定理，也不足以作优先权判断。几何手证与 Lean 核验范围另列，尤其不从内部旋不变性推导外部对应。
