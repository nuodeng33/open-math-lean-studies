# 同源而非整等距的两张 K3，一份低次数曲面与多份高次数曲面

[第 132 稿](https://rstation.ai/api/v1/papers/hodge_conjecture_132/versions/1/download)与[第 135 稿](https://rstation.ai/problems/hodge_conjecture/papers/135)研究的有标记 K3 配对，极化次数为 $2s^2d$ 与 $2d$，$s\ge2$。本组反过来重复高次数的一侧。整格结论是手证，整代数结论还使用本卷[第 822 份](../822-同源K3三重积上的整霍奇类去掉最后的二.md)对三槽 $\xi_s$ 的证明。没有对整份几何论证作 Lean 端到端核验。

* [01](./01-range.md) 给出假设与范围。对 $S^a\times S'$，$a\le19$ 时全部整霍奇类均由整代数循环实现。任意大幂仍处理至多二十个二次位置的每个分量。
* [02](./02-matching.md) 给出整基与普通两槽格的精确商。计算适用任意 d 与所有 s，包括偶数。
* [03](./03-volume.md) 计算二十一个二次槽的额外体积类及其模二修正。$S^{20}\times S'$ 的整霍奇问题恰归结为一枚明确整类。
* [04](./04-twenty-two.md) 再算二十二个二次槽的二十二枚额外方向。没有证明这些额外整类均能代数实现。

两种曲面都可以重复的计算见[混合格](../MixedPairs/README.md)。[有限算术脚本](../MixedPairs/audit.py)包含本组的指数与模二检查。
