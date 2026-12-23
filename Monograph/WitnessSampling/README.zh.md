# 第五章 · 有放回抽样与不交见证

命名空间为 `MultiplicationBudget.WitnessSampling`。对应研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [SUMSET-WITNESSES](../../MultiplicationBudget/general-degree/SUMSET-WITNESSES.md) 第 2 节，原文 SHA-256 为 `c21c68c387724652669cb3252b5b2510b77cd66be12dd7256e08777d308b0c1f`。上游为 [WitnessRows](../WitnessRows/README.zh.md)。

## 有限抽取定理

[Main](Main.lean) 的 `polynomial` 对 $h\ge3$、$|A|=|D|=N$ 的整数集和非零差重数上界 $M$，在
$$
  2048h^4 M\le N,\qquad 17|A+D|<N^2
$$
下给出 $h$ 个位置上的值 $z_i\in D$ 和 $r=h^2$ 个有序对 $(a_j,b_j)$。其 $2r$ 个端点属于 $A$ 且全异，每个差 $a_j-b_j$ 等于某两个位置之差 $z_{v_j}-z_{u_j}$。

本包允许不同位置上的 $z_i$ 相同。若需要恰有 $h$ 个不同元素的子集，且 $N\ge h$，可将这些位置的值域补足至 $h$ 个。后续计数直接使用位置编号，不用补齐。

## 一次换元控制全部碰撞

取 $R=\lfloor N/(16h^2)\rfloor$，上述条件保证 $2NM\le R^2$ 与 $16h^2R\le N$。从 $D$ 独立均匀抽取 $h$ 项。对一组有向见证 $(a,b,d,e)$ 和两个不同位置 $i,j$，指定 $z_i=d,z_j=e$ 的概率恰为 $1/N^2$。对每个 $k\notin\{i,j\}$ 以及任意 $l\ne k$，检查 $z_k$ 是否属于由 $(a,b)$ 和 $z_l$ 决定的至多 $4R$ 个排除值。

[Switch](Switch.lean) 在抽样元组与一项独立的额外样本之间交换第 $k$ 项。这个对合不改变联合均匀分布，且保留原指定项和 $z_l$。[Penalty](Penalty.lean) 与 [Survival](Survival.lean) 因此得到全部排除事件损失至多原权重的 $4h^2 R/N\le1/4$。[Kept](Kept.lean) 对超过 $12N^2$ 个有向见证和 $h(h-1)$ 个有序位置对求和，某次抽样至少保留 $6h^2$ 项。此处仅对确定的 $A,D$ 抽样。

[Collision](Collision.lean) 证明两个幸存见证若共用 $A$ 中的端点，位置对只能相同或互换。固定方向时差值不变，故一个有向端点对至多与三个有向对共端点，包括自身。计入反向后至多六个。[Greedy](Greedy.lean) 每次选一条并删除其全部冲突项，得到所需的 $h^2$ 条。
## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/WitnessSampling/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、20 个 CutRanks、1 个 Packing、29 个 ReverseBounds、22 个 Specialization、43 个 TaperedConstruction、31 个 Variations、6 个 WitnessRows，再通过[公共校验器](../verify_package.py) 检查本包。上游 187 个模块及本包 9 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。本次作者复验从空目录编译全部模块。本包 9 个模块和上游 0 个模块当次逐一重放，上游其余 187 个模块对照此前已逐一重放的空目录构建（Packing 的 181 个、WitnessRows 的 6 个）。逐项核对工具链、源码、重放记录及新旧 .olean、.olean.private、.olean.server、.ir、.ir.sig 的字节摘要。上游模块名到各后缀文件摘要的映射 SHA-256 为 `3b1ce3a489e523d91198ca736d13a85a1b899463110df60acbd8f46fdbfdf9e2`。上列公开命令会重新执行全部重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 90 条局部声明，含 67 条定理常量及 36 条源码具名证明。75 条依赖 `Classical.choice`、`Quot.sound`、`propext`，13 条不依赖公理，2 条依赖 `Quot.sound`、`propext`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|9 个 Lean 源与 check.py 的文件名到摘要映射| `ebd7e4ed88c5b7cfcfd100a604be42aefd539bae9151d8a20c045279265ca9c1` |
|187 个上游模块名到摘要映射| `53bab2764cbfde9c75bee18f3c37e60cb1a7ec98b139df2a4cc916020e00a60b` |
|check.py| `60c74697534f07aa429d409f79a2f2cf039193569530a17a942ae8547c585a51` |
|[AUDIT.json](AUDIT.json)| `77efa743443b41c48c85aa16409d46065b14716507e9206e769c019216869d7d` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `948a357e8aa9a28fb50775103fb96f684416da2da737645487917262fb2dfe6e` |
|可用 --report 复算的逐项记录| `68ab1ab2fd9e831476d16900bcfc851f2dd64f5418eeac739d557d983cbee95c` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
