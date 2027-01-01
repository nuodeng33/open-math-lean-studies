# BranchNorm

[331](../331-branch-relator.md) 和 [333](../333-pair-units.md) 中的两次实际环运算。以任意有限指标、任意含单位交换环及 Jacobson 根基内的理想为输入。回放用 Lean 4.37.1。

* [BranchNorm.adjust](./BranchNormSplit.lean) 给横切方程的修正。以 I 表示 Z 的理想，h 的剩余类生成指定节点的理想。若 b_i 与指定单位 u_i 之差在 I 加 h 的理想中，就能改 g_j 为 G_j，改 b_i 为单位 c_i。G_j 与 g_j 沿 Z 一致，c_i 与 u_i 沿 Z 一致，整个 H 表达式严格不变。
* [BranchNorm.local_lift](./BranchNormMain.lean) 作用在 D 的半局部环。I 是 Z 在其中的理想，f 和 g 是各对左、右位置的分支函数，c 和 d 是原系数。仅假定原单位乘积模全部配对方程构成的理想为平方。输出一份新单位表 C 和 D，保留每对的和及各位置沿 Z 的限制，且完整乘积在原环中已为平方。
* Move 证明两位置的变换，Block 在任意有限集合上构造相容表，Product 处理理想成员与平方的整体回收。有限集合允许为空。

程序不调用完备化或代数闭包。输入中的几何光滑性、理想的具体生成、正规性给出的函数域平方根延拓及 [332](../332-even-choice.md) 的带号推前仍为手证。尚未证明本题的单位乘积在指定横切上为平方。

核验在本目录中运行

```powershell
python -B verify.py --packages '<path-to-lake-packages>' --fresh
```

审计记录见 AUDIT.txt。PATHS.txt 在独立观察进程中读取已核验的证明依赖，没有被任何证明模块导入。
