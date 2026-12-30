# Kummer 二次式、整投影分母与低阶复核

与[有理交比和标记四点覆盖](../KummerPairs29/README.md)配读。使用 Lean 4.37.1，模块只依赖 Lean 自带环境和本目录。进入目录，用 Python 3 执行 `python verify.py`。脚本按固定工具链版本和提交号，在临时目录中以 `--trust=0 -j1 -DwarningAsError=true` 全部重编，逐条核对公理，检查 26 条证明项依赖路径，并对本地模块作 leanchecker 回放及入口的 fresh 回放。已运行的结果在 [AUDIT.txt](./AUDIT.txt)。

## 证明范围

* [Moment](./BranchMoment/Moment.lean) 从两项矩得到二次式及其行列式，证明一阶矩阵可交换时的二元判别式退化。实际只用两条可交换关系。多项式恒等式在一般交换环上证明。
* [Sums](./BranchMoment/Sums.lean) 和 [Table](./BranchMoment/Table.lean) 从有限表求和，经过逆元代换所给的和式相等、两点的缩放关系、去掉第三点的修正项，推出双和的二次系数。主入口 `BranchMoment.keyed` 将三份输入与可交换假设合并推出矛盾。在此三处可分别使用不同的有限列表。
* [Recover](./BranchMoment/Recover.lean) 中 `recover` 在任意特征异于二的域上恢复四元组至同时变号和双换位。`kernel` 在具有乘法的任意集合上证明，当第一对加性读数联合满射，且两对的二次读数处处相同，第二对的共同零点都必须落在第一对的共同零点中。
* [Digits](./BranchMoment/Digits.lean) 给出全部长度和整数底数的带号位界。`all_embeddings` 从至少一个非平凡带号块以及平凡或全轨道的剩余类条件推出底数至多三。该条件由手证中有理模型的全部共轭投影及 CM 互反律提供，证明不依赖固定长度的算例。
* [Three](./BranchMoment/Three.lean) 在一般交换环中核对换元后的交叉乘积，在整数中核对五个候选行的十个小有限域点数及判别式乘积的有限非平方检验。

## 和整道题的距离

程序不含开根理论、有限域乘法群来自曲线的解释、复乘互反律、局部类域论、费马方程、Torelli 定理或霍奇类的代数来源。逆元代换和缩放提供的输入等式保留为清楚的假设。程序证明的是这些假设所推出的矩与判别式结论、取向恢复及分母中的整数障碍。**整条几何证明仍是数学手证。**
