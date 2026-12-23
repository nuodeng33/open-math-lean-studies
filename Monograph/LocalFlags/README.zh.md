# 第五章 · 普通枢轴费用与低位特殊选择

命名空间 `MultiplicationBudget.LocalFlags`。原文为研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [LOCAL-FLAG](../../MultiplicationBudget/general-degree/LOCAL-FLAG.md) 全篇及 [ENERGY](../../MultiplicationBudget/general-degree/ENERGY.md) 第 1、2 节的单门重叠估计。使用 [ProjectiveSections](../ProjectiveSections/README.zh.md) 已证的当前特化前缀与联合微分秩。

## 同一步的两种选择

[Main](Main.lean) 的 `local_flag` 取任意可达的当前前缀 `State` 和任意仍有下一门的零起始位置 $i$。当前枢轴集 $D$ 包含零，$|D|=i+2$。记 $c_i$ 为原始输入秩亏损，$h(u)=\#\{v\in D:v>u\}$。可以先选普通输入次数 $a\ge b$ 和新枢轴 $z\notin D$，使 $a+b\in D\cup\{z\}$ 且扩展后的记录可达。令
$$
 N=\#\{v\in D:0<v<b,\ a+v>z,\ a+v\notin D\},\qquad
 \ell=h(a)+h(b)+N,\quad \beta=\min(b,(z-a)_+).
$$
则 $h(\beta)\le\ell\le c_i$。若 $b=0$ 或 $z\le a$，有 $\ell\ge i+1$，即至少为当前正枢轴数。

固定上述同一普通选择，存在 $p,q\in\mathbb N$，$p+q\le c_i-\ell$。从全部 $\le\beta$ 的正枢轴中排除至多 $p$ 个后，任取其余一个作第一输入。再排除至多 $q$ 个后，任取其余一个作第二输入。第二个排除集合允许依赖第一输入。每一对都能获得实际的下一记录，旧枢轴保持，所选和进入其枢轴集。两种选择从同一前缀出发，特殊选择的下一记录不要求具有普通选择的 $z$。若正枢轴数大于剩余总额，则两个可选集合都非空。`State.next` 可继续延伸。

## 微分与赋值

1. [Residue](Residue.lean) 先把整系数多项式放入赋值子环上的多项式环，再逐系数映到剩余域，保留乘积恒等式。[High](High.lean) 从新记录减去旧枢轴上的全部读出，剩下的向量在所有旧枢轴行消失。新表中只有 $z$ 行能提供该剩余方向。因此在次数严格超过 $z$ 处，原乘积仍由旧表行给出。
2. [Data](Data.lean) 在剩余域固定旧表与第一因子 $f$，对第二因子 $g$ 求变分。若 $\delta g$ 非零，其次数 $v$ 是旧枢轴，且 $v<b$，因为 $g$ 的 $b$ 行已归一化。若 $a+v>z$，则 $f\delta g$ 最高行由旧表决定，故 $a+v\in D$。这证明第二输入的变分可由 `usable` 行读出。该推理也适用于乘积落入旧空间的情形，无须把特化后的乘积当作必然新方向。
3. [Counts](Counts.lean) 核算 $2|D|-\ell$ 等于 $\le a$ 的行数加 `usable` 行数。[Ordinary](Ordinary.lean) 从两项各扣去一个归一坐标，其余数分别扣去第一变分秩和固定第一因子后的第二变分秩，得到两个非负余额。由上游的联合秩下界，两项余额之和至多 $c_i-\ell$。
4. [ChoiceRank](ChoiceRank.lean) 在任意允许的最高位置重新归一化，用比值导数和旧归一坐标为一推出可选位置数至少为微分秩加一。这里没有假定旧归一坐标在新赋值下仍为最高位置。第二输入若有高于 $\beta$ 的行，[Restrictions](Restrictions.lean) 固定其中的可用行，跳过已归一的最高行。这就固定了所有高行，所剩的低行自由度给出 [Budgets](Budgets.lean) 的第二份余额保证。若 $b=\beta$，无需固定任何高行。
5. [Composition](Composition.lean) 将剩余域赋值拉回原域，保持前缀常数和消失条件。[Lift](Lift.lean) 验证最高坐标次序在复合赋值下确实对应所选的剩余位置。[Selection](Selection.lean) 两种操作数次序均可用，选择较大者作为第一因子。[Positive](Positive.lean) 把估计限制到正枢轴时同时从候选与全集去掉零，不增加预算。

## 重叠与阈值

[Costs](Costs.lean) 将普通费用与原上游 `ReverseBounds.cost` 比较。$a<z\le2a$ 时，[Density](Density.lean) 使用原密度。$z>2a$ 时取 $(\log_2 z-1,\log_2 z]$ 上的单位密度，所有会重叠的正旧枢轴都高于 $a$，各自拥有两份费用。两种密度均有单位积分，支撑在 $(\log_2 z-2,\log_2 z]$ 中。`Selection.overlap_bound` 对任意在旧枢轴中选择的密度族给出两倍重叠和至多 $\ell$，允许任意子集缺席。`Selection.large` 还证明，若 $c_i<d$ 且至少 $d$ 个当前枢轴不低于 $M$，则 $\beta\ge M$ 且 $z\ge2M$。这一步可用于逐段更新的抽样准备。

## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/LocalFlags/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、20 个 CutRanks、19 个 ProjectiveSections、29 个 ReverseBounds、22 个 Specialization、43 个 TaperedConstruction、31 个 Variations，再通过[公共校验器](../verify_package.py) 检查本包。上游 199 个模块及本包 20 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。本次作者复验从空目录编译全部模块。本包 20 个模块和上游 0 个模块当次逐一重放，上游其余 199 个模块对照此前已逐一重放的空目录构建（Packing 的 180 个、ProjectiveSections 的 19 个）。逐项核对工具链、源码、重放记录及新旧 .olean、.olean.private、.olean.server、.ir、.ir.sig 的字节摘要。上游模块名到各后缀文件摘要的映射 SHA-256 为 `d02dcf27b51bba849af2ced4ac5e87da45eb165e05fbc9bb0f15a23becd17501`。上列公开命令会重新执行全部重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 209 条局部声明，含 171 条定理常量及 81 条源码具名证明。191 条依赖 `Classical.choice`、`Quot.sound`、`propext`，15 条依赖 `propext`，2 条不依赖公理，1 条依赖 `Quot.sound`、`propext`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|20 个 Lean 源与 check.py 的文件名到摘要映射| `5277cad32c4c15d2237b1776326ba91b3af892be57eb80bf0f60f5f496e02cbf` |
|199 个上游模块名到摘要映射| `0ccc58f331e0b6a17b48fdc6116cc5127c2f445e15a417c0eb1a7e18e35a1544` |
|check.py| `547746bde286c54bb68940e51e4bf577c9ff9d72d2d49bbfcfef6b287cd7ece2` |
|[AUDIT.json](AUDIT.json)| `781547183ae066b5bf3fbff846f03aa5b8fb57f0660911512765dd2eb4b6cc0e` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `0fa3b9708aa55e3ca7409ccce3c07bebcf255cc88755c1f1927fd7a92479e2b8` |
|可用 --report 复算的逐项记录| `13466574f6b9875285a30f6861ceedb92597942cbde7224ce69e6a001a4f4b66` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
