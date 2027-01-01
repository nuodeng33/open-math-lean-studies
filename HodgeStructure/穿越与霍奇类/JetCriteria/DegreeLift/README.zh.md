# 费马字符长度，原文猜想 4.1 的反例

这是有限字与整数关系的独立 Lean 4.37.1 核验。目标为 [Miranda、Movasati、Rufino、Villaflor，arXiv:2609.27301v2，第 38 页猜想 4.1](https://arxiv.org/pdf/2609.27301v2#page=38) 的原文量词。结论只反驳一个关于表述层数的数论下界。反例字来自费马曲面的 $(1,1)$ 型，**不反驳霍奇猜想**。若另要求先删去所有可消子字并重算剩余最小分母，则问题已经改变。

## 结论与直接入口

* [DegreeLiftWitness.lean](./DegreeLiftWitness.lean) 的 `DegreeLift.not_conjecture41` 否定原文形式的猜想。更强的 `no_finite_fibres` 连函数无界都不必假设。任何对每层所有例外字给下界的自然数函数，都不可能每个纤维有限。
* 同一模块中的 `unbounded_exceptional` 给出任意门槛以外仍有 12 的倍数层和一份例外字。`witness_family` 给出每个正倍数层的同一份字及长度至多三。
* [DegreeLiftShort.lean](./DegreeLiftShort.lean) 的 `alpha_level_exact` 给出该字原层商长度恰三，`alpha_lift_exact` 给出即使允许任意外层标准关系，长度仍恰三，`exact_min_on_multiples` 给出原文备注 4.14 的 $f_0(d)$ 在每个 $12\mid d,\ d>1$ 时恰三。

## 原文与形式化如何对应

[DegreeLiftWords.lean](./DegreeLiftWords.lean) 给出全部定义。只用 Init。分数 $a/d$ 始终取 $0<a<d$。自由整数群的元素在所有相容整数测试上取值。`Probe.scale` 要求分子分母同时正倍扩大时取值不变。`letter_eq_iff` 证明两个分数符号相等恰当且仅当交叉乘积相等，证明中包含每一单点的示性测试。有限整数线性组合在所有示性测试上的值就是各符号的重数，故这种编码不额外识别任何自由群元素。虽外层函数类型比自由群大，所有量词均受 `InLevel` 或有限整数生成的 `Span` 限制。`InLevel` 的正负两列允许任意整数重数。`Span` 是含零、有限加法和取负下的最小闭包。

* [定义 3.9–3.10](https://arxiv.org/pdf/2609.27301v2#page=27) 及定义 4.1–4.3 对应 `Balanced`、`HodgeGen`、`HodgeAt`。先在一个公分母上写全字，再要求对每个与层数互素的乘数，余数和的两倍为字长乘层数。字母可有不同的实际分母。此写法也容许奇长度。`HodgeAt` 取全部这些生成元的整数张成与所在层相交。这里的反例只需长度四的偶字。
* [定义 3.6–3.7](https://arxiv.org/pdf/2609.27301v2#page=25) 和[定义 4.4–4.5](https://arxiv.org/pdf/2609.27301v2#page=31) 对应 `LinearAt`、`StandardAt` 和 `UsualAt`。线性群由相反对和偶层单个半点生成，再与所在层相交。标准部分在 $d=pk$ 层取素数 $p$、$k\ge3$ 的原文整张表，含单位作用。
  标准字有 $p$ 份 $i+jk$ 和一份 $-pi$，$p=2$ 时再含 $k=d/2$。原文 $p=3$ 的一行把 $i$ 排作 $p$，这里按该定义首句统一使用 $p\nmid i$，且 $k\nmid i$ 正是这些字母在模 $d$ 下都非零的要求。后者若不满足，原式中的 $-pi$ 为零，并非原文字母。事实上 `pass_standard_word` 连这两项限制都不需要，直接对所有 $i$、所有 $k>0$ 检查所给公式，所以缩小标准表不会消除反例。
* [定义 4.10 及式 (27)、(29)](https://arxiv.org/pdf/2609.27301v2#page=35) 对应 `HasRep`、`minimum`、`liftedLength` 和 `levelLength`。重数 $m$ 用 $|m|$ 个同符号字母编码。任一正负表的长度至少为合并同类项后的绝对值和，且逐符号以净重数写表可取等。故在所有表上取最小值正是商长度。`minimum` 的空集默认值不参与结论，`has_rep_self`、`alpha_three`、`alpha_lift_three` 和 `minimum_spec` 提供相应非空性与真最小值。
* [猜想 4.1](https://arxiv.org/pdf/2609.27301v2#page=38) 对应 `Conjecture41`，函数取自然数值，纤维有限指每一纤维可被一张有限表精确列出。是否把零计入自然数不影响这次否定。`no_finite_fibres` 不要求函数无界，故对更宽的函数范围也成立。

## 证明结构

反例字为 $(1,8,9,6)/12$，提升到每个正倍数层。保留分数分母约分后为三的幂的字母个数的奇偶性。标准表中若目标分母不是纯三幂，根中没有这类字母；若是纯三幂，$p=3$ 时三根全部命中，$p\ne3$ 时恰一根命中。`DegreeLiftMark.lean` 以倍乘和整除直接证明，`DegreeLiftDetector.lean` 将它用于每一个生成元及任意整数关系。这里标记在零字母的扩展值为一，合法字从不使用零。反例字中仅 $8/12$ 命中，故不是标准加线性组合，又可删除 $6/12$，长度至多三。

`DegreeLiftCentre.lean` 补充有符号下界。对公倍数 $D$ 考查 $2\lfloor Da/d\rfloor-D$ 并取模 $2D$，证明整个关系群在所有充分可除的层上取值为零。`DegreeLiftShort.lean` 据此排除长度零、一、二的任意带符号表示。它们只能消去，或者本身为半点或相反对。

## 验证

在本目录运行

    python -B verify.py

脚本由临时新目录重编七个 Lean 模块，只用官方 Lean 4.37.1 及其标准库，强制 `--trust=0 -j1 -DwarningAsError=true`。审计 76 条公开定理的公理依赖，只允许 `propext`、`Classical.choice`、`Quot.sound`。`PATHS.txt` 是独立读取证明项常量的观察程序，逐一核对 29 条真实证明路径，不被任何定理导入。最后用 `leanchecker` 逐模块及 `--fresh` 回放。核验记录见 [AUDIT.txt](./AUDIT.txt)。
