# 任意交换环上的等方标签

配合[无非平凡自同构的 K3 手证](../CircuitGeometry/07-无自同构的K3.md)。

[IsoInsert.all_lengths](./IsoCases.lean) 证明如下。给交换环 $R$ 及 $d\ge1$，在 $d+1$ 份双曲平面正交和内，对每一个 $2\le m\le2d+2$，可取 $m$ 枚向量 $v_i$，使每枚以及总和都满足整二次值为零，并给出 $m$ 枚向量 $w_i$ 满足 $B(v_i,w_j)=\mathbf 1_{i=j}$。没有对底环作特征或整环限制。

[IsoInsert](./IsoInsert.lean) 的做法是在旧表中任选一个标记，添加双曲基两枚，旧标记减去新双曲基中第一枚的适当倍数，将总和调回二次值零，并同步修正对偶向量。 [IsoBox](./IsoBox.lean) 以任意若干个标准基元素为初始表。将手证第 1 节中的 $e_1,f_1$ 视为新添两枚，选 $e_2$ 作被调整的旧标记即得同一种构造，排列差异不影响陈述。

取 $d=8$ 后，$m=2,\ldots,18$ 全部在覆盖范围内。再加一份保留的双曲平面，可在十份双曲平面中放入第 $m+1$ 个位置。最后位置的两种选法及其在各真子表上的共同识别，见 [EichlerLean](../EichlerLean/README.md)。两包单独核验，未将其作为一个端到端几何证明。

## 核验

要求 Lean 4.37.1 和 [verify.py](./verify.py) 指定提交的已编译依赖。在本目录执行
```powershell
python verify.py --packages '../Lean/.lake/packages'
```

脚本用 `--trust=0 -j1 -DwarningAsError=true` 在空目录重编，检查 26 份声明、13 条证明路径及 4 个本地模块，再运行 `leanchecker --fresh IsoAudit`。证明路径见 [PATHS.txt](./PATHS.txt)。
