# 第五章　十门起的代数障碍

研究基线为 [KHAN-SIEVE.md](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/general-degree/KHAN-SIEVE.md)，原稿 SHA-256 为 `f0139bb17fb60f9062f238195cbec0d2eea7ec5228e6782f44d63064677a8bf6`。Khan 的原稿给出十九门起的障碍。此处沿用其代数独立输出、定义域生成元和末门取余思路，并接入本项目的早期基计数、强制坐标与末两门消元。[KhanBounds](../KhanBounds/README.zh.md) 已覆盖十四门起的无限段。

## 结论

命名空间为 `MultiplicationBudget.KhanSieve`。允许任意中间升次与抵消，读出须恰好为指定次数。给定自然数 \(m\ge10\)，有
\[
 d(m)\le D(m)<m(m-1).
\]
[Main](Main.lean) 中 `independent_lt` 对任意指定特征零扩域的代数独立输出点给出严格上界，`noIdentity_lt` 处理同次可达集没有非零有理恒等式的情形。随后 `rational_obstruction`、`algebraic_lt`、`real_lt` 分别得到恒等式、代数边界和实边界。

对任意 \(r\ge m(m-1)\)，[Closure](Closure.lean) 中 `closed_identity` 给出的有理多项式非零且在整个同次欧氏闭包上消失。`nowhere_dense` 证明该闭包内部为空。`independent_separation` 对每个系数在有理数域上代数独立的实目标给出统一于可达点的正距离，`some_separation` 证明存在这样的分离目标。距离下界依赖于目标。本包未判定九门及以下的任何未决精确值。

## 十至十三门的有限部分

1. [Recorded](Recorded.lean) 将真实历史与其枢轴表、生成域、累计参数损失及最近一次乘积一起保存。即使最终输出比中间最大次数低，证明也保留所有高次消去约束。
2. [EndPair](EndPair.lean) 与 [Repeated](Repeated.lean) 对两次使用同一有序输入次数的末两门联合计数。若新最大次数等于输出次数，首项不相消，联合计数比两次普通计数节省两项，有限筛只用其中一项。若新最大次数超过输出次数且两因子同次，首项相消，联合计数节省四项。仅有一个枢轴高于输出时，扣去已经计算的一项，有限筛再补记三项。不同消元方法没有重复收费。
3. [Window](Window.lean)、[Growth](Growth.lean) 和 [TerminalRanks](TerminalRanks.lean) 把上界、增长限制和末门费用传回前缀。只需保留前四个最大枢轴，逐步考虑秩和至多三的六类输入，并检查真降次的端点。末端只需检查 \(m(m-1)\) 及其后的两个次数。其余更高次数由不等式统一排除。
4. [Sweep](Sweep.lean) 的布尔递推允许损失下界偏小。[PathCheck](PathCheck.lean) 与 [Closing](Closing.lean) 证明实际反例必被保留下来。十、十一、十二、十三门各六种初值的否证均由 Lean 内核求值。四个预算相应得到 \(d,D\) 的上界 \(89,109,131,155\)。原稿的整数枚举程序仅用于外部对照。

## 复验

先按 [Legacy4371](../Legacy4371/README.zh.md) 从固定依赖构建核心。在仓库根目录指定已经核对的核心构建目录与新报告路径，运行

```sh
python3 -IB Monograph/KhanSieve/check.py --core-build "$CORE" --report "$REPORT"
```

编译使用 Lean 4.37.1、`--trust=0`、禁用隐式变量推断、警告视为错误。每个模块均从其导入环境重放。核验后对照 [声明表](DECLARATIONS.tsv) 和 [机器记录](AUDIT.json)。[独立数学审查](../Audit/KHAN_SIEVE_REFEREE.zh.md) 另验末两门收费和全部路径的覆盖。[独立盲审](../Audit/KHAN_SIEVE_BLIND.zh.md) 重建后从外部使用四个阈值和闭包障碍。

|复验对象|SHA-256|
|---|---|
|37 份 Lean 源与 check.py 的有序 sha256sum 清单|`e57701d7da45619f45029bcf6c24259c7e1fb492da04e07d5ef529e56eb0f3bb`|
|check.py|`bceb6f2ad53f7bc06521ffe1674ac003c1cec0338a0e9a8c74f696b924d943ca`|
|AUDIT.json|`e7aac5a01ae9f90bc325ebe1a5115887528d62be911c4b26c3f1d878ff6fee4c`|
|DECLARATIONS.tsv|`086bf7962908c15b34961f297e50a7c8b45e728b84360ea3a7c59990e6191785`|
|完整逐项报告|`cca28032750d8068a218a04354a7d54e2498d862f02b27dca6fc8a8c48671438`|
