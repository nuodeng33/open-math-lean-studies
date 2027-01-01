# 共用中间格的整数最优性，Lean 核验范围

[第 137 份](./137-ordered-lattices.md)中的整数指派部分已经在 Lean 4.37.1 重建并独立回放。这个包只处理一列的最优格、同标号共用及赋值首项传递。没有形式化几何与全幂霍奇结论。

* [MixedPrice.lean](./MixedPrice.lean) 给出零起编号的相邻差、价格及倍率。每一行减去价格后在对角位置取到最大值。允许负赋值。任意两条相同行得到同一倍率。
* [MixedColumn.lean](./MixedColumn.lean) 验证任意排列的赋值和不超过对偶代价，所给价格达到对角值且为最小代价。同时验证最后一行若在任一竞争字母组上满足前缀不等式，中间格也满足它。
* [MixedFrame.lean](./MixedFrame.lean) 中 `KSMixed.simultaneous` 同时给出上述一组共享数值，包含系数赋值损失为零。高度 $n$ 和可用字母数 $m$ 均为任意自然数，要求 $0<n\le m$。
* [MixedAudit.lean](./MixedAudit.lean) 与[检查记录](./MIXED-VERIFIED.txt)列出十三项声明的公理。仅见标准三项中的子集。另由[独立只读检查器](./MIXED-PATHS.txt)追踪主定理到十二项引理的实际证明项引用。

在同一 Lean 版本、具有[脚本](./mixed-replay.py)所列提交的依赖目录下运行

```text
python mixed-replay.py --packages <.lake/packages>
```

该脚本对本地四个模块在独立空目录启用 `--trust=0 -j1 -DwarningAsError=true` 编译，检查十三条公理列表及十二条证明项路径，再分别调用 `leanchecker --verbose` 和 `leanchecker --verbose --fresh MixedAudit`。依赖库使用给定提交已有的编译产物。该回放不包括把形式赋值解释成真实格、对偶复环面和同态、Pieri 计数、整三角子式及几何循环的证明。
