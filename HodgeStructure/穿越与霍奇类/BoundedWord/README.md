# 有限整群环中的显式界

对有限群 $G$，给正整数 $m$、任意 $g\in G$。在 $\mathbb Z[G]$ 中取
$$
        Y=(1+mc)-[g],\quad z_j=m^{d-j}Y^j\quad(0\le j\le d),
                        \quad z_*=-\sum_{j=0}^d z_j .
$$
[WordOperator.weighted](./WordLabels.lean) 证明若所有 $t_i$ 的每个整系数都满足 $|a|\le L$ 且 $c>2L$，则
$$
           \sum_i z_i t_i=0\quad\Longleftrightarrow\quad
                            \forall i,\ t_i=t_* .
$$
标号类型为 $\operatorname{Option}(\operatorname{Fin}(d+1))$，星号标签取 none。特例 [fixed_three](./WordLabels.lean) 固定 $L=1,\ c=3$。适用于[合数阶记录第 7 份](../CycleComposite/07-至多两个素数和显式常数三.md)的循环群表。Lean 的群环命题无须群交换，也无须 $[g]$ 生成整个群。用于几何时应另行检查结构群、模板及相应的上同调识别。

## 证明如何避开实范数与除法

[WordOperator](./WordOperator.lean) 在任意有限指标集上取任意自映射 $\sigma$，用
$Yv(i)=(1+mc)v(i)-v(\sigma(i))$。在绝对值最大的一项比较可知，若 $|Yv(i)|<mc l$ 逐项成立，则 $|v(i)|<l$ 也逐项成立。

[WordGuard](./WordGuard.lean) 写 $F_n=\sum_{j=0}^n m^{n-j}Y^j v_j$，其中所有 $v_j$ 的系数绝对值都小于 $c$。对所有正整数 $l$ 同时归纳。若 $Y^n w=l F_n$，则 $w$ 的每项绝对值小于 $lc$。从 $n+1$ 降一步时，将前一层归纳命题用于 $Y(w-lv_{n+1})$ 及倍数 $lm$，再应用上段估计，得 $w-lv_{n+1}$ 的每项绝对值小于 $l$。

[WordUnique](./WordUnique.lean) 取 $l=1,w=0$ 就迫使最后一项为零，倒推所有项。令 $v_j=t_j-t_*$ 即得有界表的共同取值。[WordGroup](./WordGroup.lean) 通过群环系数计算将群环上的左乘转成以上整数算子，最后 [WordLabels](./WordLabels.lean) 回到含星号标签的实际加权和。

## 复算

在本目录执行
```powershell
python verify.py --packages '../Lean/.lake/packages'
```

[verify.py](./verify.py) 钉住 Lean 4.37.1 及各依赖提交，以 `--trust=0 -j1 -DwarningAsError=true` 在临时空目录重建。逐一审计 30 份声明，只许 propext、Classical.choice、Quot.sound，再检查 [15 条证明路径](./PATHS.txt)，回放 6 个本地模块和 `leanchecker --fresh WordAudit`。结果见 [AUDIT.txt](./AUDIT.txt)。这些核验只涵盖上述明确的群环定理。
