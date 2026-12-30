# 乘积纤维的整数读数，Lean 核验范围

配套[独立几何手证](../691-简单分歧曲线的偶数槽乘积纤维.md)。这是对**节点读数的全部有限组合步骤**的 Lean 形式化。几何上为何满足替换方程、匹配微分如何构造原始代数循环、混合霍奇论的开部与边界推理仍为手证。此目录不是整道霍奇猜想的端到端核验。

## 输入和三个可直接复用的结论

用从零起算的字母集 $I=\mathrm{Fin}\ n$、位置集 $P=\mathrm{Fin}\ k$，$R$ 为任意特征零交换整环，可取 $\mathbb Z$、$\mathbb Q$ 或 $\mathbb C$。有向边表 $G$ 无自环，任意两点有有向路径。用任意交换幺半群的元素 $z_i,u$ 表示临界值及目标乘积。文字 $x:P\to I$ 的读数为 $c_x\in R$。

[NormTensor.Detects](./NormFibre.lean) 恰为两件事。对每条边 $i\to j$ 和每个字 $y$，
$$
                  \sum_{p:y_p=i}c_{y[p:=j]}=0.
$$
并且 $c_x\ne0$ 蕴含 $\prod_p z_{x_p}=u$。没有把图中非边的方程、各字出现次数相同、矩形分拆、特征表示不可约性作为假设。

1. [fibre_exact](./NormFibre.lean) 证明上述输入与**唯一的**矩形标准表整基展开等价。若 $c\ne0$，必有 $k=nr$ 且 $u=(\prod_i z_i)^r$。线性组合只用 $R$ 中的系数。取整数时不曾对整形展开除以阶乘。
2. [first_alternating 与 first_sign](./NormFibre.lean) 在 $k=n$ 时将所有读数锁定为一份整体标度乘排列符号。即使只给路径图，也不必输入全图方程。
3. [grid_product、repeat_first 与 realize](./NormRealize.lean) 将每个基项精确写成首份归一读数的若干拷贝，按一张实际的槽双射重新排放。给任意谓词 $P(c)$，若它含零、对 $aw+t$ 封闭，并能在乘积相符时实现首份的所有该类外积，则所有合格读数都满足 $P$。这是抽象消去定理，几何应用要另给首份和闭包性。

## 证明路径

| 模块 | 核心内容 |
|---|---|
| [NormMoves](./NormMoves.lean) | 显式替换的双重求和，不同位置交换，同位置给矩阵单位括号。沿有向路径传播并读出对角重数。 |
| [NormCube](./NormCube.lean) | 在任意有限二元位置集合上，由逐点扩张和为零推导强制纳入和排除位置后的总和为零。切换一元素给双计数，再逐项容斥。 |
| [NormPrefix](./NormPrefix.lean) | 每次固定两字母以外的位置，用二元总和证明字典序最早的非零项必为格字。 |
| [NormColumns](./NormColumns.lean) | 以各字母出现的次序为列号，列内每种字母一次且按位置升序。 |
| [NormBlocks](./NormBlocks.lean) | 只在同一列内作排列，定义其整体符号。一个位置替换后若非零，恰有另一位置可替换，两个符号相反。 |
| [NormSpan](./NormSpan.lean) | 消去最早项，以可能支撑的字典序上闭包基数作真递降；首项为一，得到任意槽数的存在性与唯一性。 |
| [NormFibre](./NormFibre.lean) | 任意目标幺半群的乘积条件，以及一个完整块时全部读数的精确公式。 |
| [NormRealize](./NormRealize.lean) | 经实际槽双射验证符号为各列符号的积，再由单一归一输入和有限次线性组合实现全部解。 |
| [NormAudit](./NormAudit.lean) | 逐项公理清单，未作为证明输入。 |

上述基向量以格字为索引。把第 $p$ 个位置写入第 $x_p$ 行的下一格就是通常的标准矩形表。机器证明用格字本身，不另依赖标准表的钩长计数公式。

## 复核

使用 Lean 4.37.1，指定已编译好且与 [verify.py](./verify.py) 中提交完全一致的 Lake 依赖目录。

```powershell
python verify.py --packages '../../Lean/.lake/packages'
```

脚本在单独空目录从这九份本地 Lean 源文件重编，参数 `--trust=0 -j1 -DwarningAsError=true`。它逐项检查依赖版本、源码禁用构造、公理限制和 31 条实际证明项路径，随后作本地模块回放与 `leanchecker --fresh NormAudit` 全传递依赖回放。[观察器](./PATHS.txt) 独立运行，不被任何证明引入。它核查声明调用关系，不改动各模块环境。完整输出见 [AUDIT.txt](./AUDIT.txt)。
