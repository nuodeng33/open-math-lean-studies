# 相对弧、有限运输和公共二次部分

对应[数学手证](../ArcPrym/README.md)。以 Lean 4.37.1 运行 `python verify.py`，在临时目录逐模块以 `--trust=0 -j1 -DwarningAsError=true` 重编。5 个模块，25 个命名声明的公理上界为标准三项，10 条证明项路径，本地模块回放及 `leanchecker --fresh`。见 [AUDIT.txt](./AUDIT.txt)。

* [Graph](./ArcPrym/Graph.lean) 从秩一矩阵在另一条线上的非零作用，以及一枚交织自映射保持各条像线的条件，推出异色相连时的统一特征值。
* [Local](./ArcPrym/Local.lean) 核验颜色不同时的相位差、两端系数、交叉同态的首项、二点比值与非交换共轭下的整除式。
* [Split](./ArcPrym/Split.lean) 核验每份可独立反号时的型差、有限表奇偶关系，以及补入二次字母的长度和总量。
* [Transport](./ArcPrym/Transport.lean) 区分共轭后仍固定全部高层标记与有限层共轭公式这两份代数输入。

几何层面的弧提升、相对同调、选点、全部导投影及 Fermat 实现为手证。
