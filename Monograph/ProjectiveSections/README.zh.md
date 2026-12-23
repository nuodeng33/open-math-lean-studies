# 第五章 · 当前特化前缀上的输入射影对

命名空间 `MultiplicationBudget.ProjectiveSections`。对应研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [LOCAL-FLAG](../../MultiplicationBudget/general-degree/LOCAL-FLAG.md) 开头的泛型选择及 [PROB-PACK](../../MultiplicationBudget/general-degree/PROB-PACK.md) 第 1 节。上游为 [Specialization](../Specialization/README.zh.md)。沿用零起始的门位置 $i$，所以原稿的当前空间维数写作 $|D|=i+2$，含常数枢轴。

## 核心陈述

[Main](Main.lean) 的 `ordinary_pair` 从任一当前前缀出发，保留其枢轴基表。要求该表的系数属于赋值环 $O$，受固定前缀的导子空间 $S$ 逐项固定，且 $O$ 在有理数上平凡。这些条件由 `state_start` 在任意原始前缀给出，`State.next` 在后续门保持。设 $c_i$ 为 [Variations](../Variations/Charges.lean) 已定义的原始输入秩亏损。则存在保持该前缀的赋值 $B$，在其剩余域中，两个输入的归一化坐标 $x',y'$ 满足
$$
  2|D|\le c_i+\operatorname{rank}(\mathrm dx',\mathrm dy')+2 .
$$
秩对固定基环像的全部导子计算。归一化在各自最高非零剩余行进行。$B$ 同时给出下一空间的实际记录，两个输入次数之和在下一枢轴集中。若和是旧枢轴，记录仍可增加另一个方向。这个命题提供局部选择的联合秩输入，尚未据此核算缺行费用或低次特殊选择。

## 不依赖几何纤维维数定理的证明

1. 令 $R$ 为 $O$ 中被 $S$ 固定的元素组成的子环，$I$ 为其中在 $O$ 中非单位的元素。[Ground](Ground.lean) 给出 $I$ 极大且剩余域 $R/I$ 特征零。对有限非全零坐标族 $v$，记 $M$ 为其 $R$ 线性包。在每个保持 $R,I$ 的赋值延伸中，取 $z\in M$ 非零、$M/z$ 全部整的图。若有限集 $H\subset M$ 在每张这样的图上至少有一个 $h/z$ 为单位，就称它覆盖这些图。
2. [Cover](Cover.lean) 先用各原始坐标构造覆盖。上游的齐次模降阶引理表明任一覆盖都存在 $n$ 使 $M^{n+1}\subseteq\langle H\rangle_R M^n$。因此固定 $H$ 的导子必然固定所有坐标。[Axes](Axes.lean) 得 $\operatorname{rank}\mathrm dv\le |H|$。
3. [Minimal](Minimal.lean) 取基数最小的覆盖和其中一个非零 $z$。任给 $a_h\in R$，$h\in H\setminus\{z\}$，$|H|-1$ 个线性式 $h-a_hz$ 不能覆盖。于是在某个延伸中这些式按同一坐标归一后全落在极大理想中。原覆盖迫使 $z$ 经同样归一后为单位。[Interpolate](Interpolate.lean) 得到 $h/z$ 的剩余值可同时任意预设。
4. 令 $A$ 为 $R$ 和 $M/z$ 生成的子环。[Density](Density.lean) 用这些预设值证明，若 $R$ 上多项式在该比值族的值属于 $IA$，则它在 $R/I$ 上的系数全为零。由此 $IA$ 与所有剩余多项式非零的求值组成的乘法集不交。[Generic](Generic.lean) 取避开该乘法集的素理想，[Dominate](Dominate.lean) 局部化并取支配赋值，逐项核对极大理想的收缩。于是同一张图中全部 $|H|-1$ 个比值在剩余域中代数独立。
5. [Differentials](Differentials.lean) 在任意特征零基域上用形式光滑性提升到对偶数，给独立坐标指定任意导数。由 [Coordinates](Coordinates.lean) 换归一化坐标，[Survival](Survival.lean) 得到归一后剩余坐标的微分秩至少为原秩减一。
6. [Segre](Segre.lean) 将两个非零输入坐标组成 $v_{ij}=x_i y_j$。固定全部乘积后再固定一个非零 $x_i$ 即可固定两个列表，所以这一步最多损失一维。对乘积族再用前一步，归一化的乘积即两个归一化输入的乘积。[Original](Original.lean) 用当前表的系数读回单射接上真实门的原始联合秩，合计至多损失两维。

## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/ProjectiveSections/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、20 个 CutRanks、29 个 ReverseBounds、22 个 Specialization、43 个 TaperedConstruction、31 个 Variations，再通过[公共校验器](../verify_package.py) 检查本包。上游 180 个模块及本包 20 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 167 条局部声明，含 131 条定理常量及 64 条源码具名证明。146 条依赖 `Classical.choice`、`Quot.sound`、`propext`，18 条依赖 `propext`，2 条不依赖公理，1 条依赖 `Quot.sound`、`propext`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|20 个 Lean 源与 check.py 的文件名到摘要映射| `012346af4b190f54b5488b28cb6c6b1b38ef3333f75e601e659e2e80fe603734` |
|180 个上游模块名到摘要映射| `ad5da810fbceffac87b49e0bcccc231dc647c30133a2721706bbb9d3202d2978` |
|check.py| `ff1e4e8e1894d7556565682f7d75d448354b2ca9df4b85ac4db278389cda33bb` |
|[AUDIT.json](AUDIT.json)| `ae86aedc46737b3417c45fc43491a1bbcac807f7abeacbf8b6a05b3ac22ecae9` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `318ed4e1eccfb17906d80dbff3dc4f4b8808622490893517e40446f70c26bd9a` |
|可用 --report 复算的逐项记录| `ff6428c0fe6aa4631aa5d5bdc8f2fb6acc7d5254d95be0ce4012179ba90d3a9a` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
