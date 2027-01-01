# GraphPayProof　整数余数表的一次整体消去

这是 [462](./462-graph-cost-smith.zh.md) 的整代数核以及稍强的链同伦判别。独立包 [GraphPayProof](./GraphPayProof/)，主入口 [GraphPay.smith_transfer](./GraphPayProof/GraphPayMain.lean)，[回放日志](./GraphPayProof/AUDIT.txt)。

## 实际定理

以任意指标集给出各自已作 Smith 分解的整基。基向量有次数、配对的另一端及非负整数微分权 $a_i,b_j$。非零权将基向量送到其配对端的相应倍数，配对端权为零且次数低一。单项可自配且权零。对保次链矩阵 $F$，写 $j^*$ 为靶配对端。整链同伦能同时把每个 $(j,i)$ 的系数改为
$$
                F_{ji}\bmod\gcd(b_{j^*},a_i).
$$
模零保原值，其余取最小非负余数。两份链矩阵整链同伦、余数表相等、对所有整数模量的逐列循环读数相同，以及每位置仅作一次指定模量的生成元测试相同，四者等价。

[GraphPayInt](./GraphPayProof/GraphPayInt.lean) 用 Bézout 及欧氏除法处理同一枚同伦参数必须同时作用于两档的情况。[GraphPayGrid](./GraphPayProof/GraphPayGrid.lean) 给全矩阵同一份次数一的同伦，实际余数同时成立。[GraphPayDetect](./GraphPayProof/GraphPayDetect.lean) 证明同伦到全部读数到指定列再到余数相等，并反向构造所需同伦。[GraphPayMain](./GraphPayProof/GraphPayMain.lean) 核对余数矩阵仍保次、仍为链映射及全部范围界，最后汇总。

这里的读数在 Lean 中逐列用整除、整线性组合明定。模 $n$ 上 $x e_i$ 为循环指 $n\mid a_i x$，目标第 $j$ 枚为边界指其系数在 $b_{j^*}\mathbf Z+n\mathbf Z$。没有额外假定所有系数环都是域。应用到有限自由链复形，Smith 分解的存在及这些逐列条件与通常同调的识别沿用手证。后续的映射同伦、体积、霍奇及几何结论均未由该包形式化。

## 核验

Lean 4.37.1，五模块。用 [verify.py](./GraphPayProof/verify.py) 固定依赖版本，临时干净目录逐份执行单线程、信任级零、警告作错；13 个定理公理表只允许 propext、Classical.choice、Quot.sound。另用独立行走器读取证明项，主定理至另外 12 个定理的依赖路径全部存在。五个本地模块按内核回放通过，入口 GraphPayAudit 使用 leanchecker --fresh 成功。AUDIT.txt 的 SHA256 为 0fc968f9b6cdb9dab4355bc4ce78d5351288053237bbf02d7ee1756c477e04cb。
