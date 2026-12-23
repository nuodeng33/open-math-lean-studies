# 第五章 · 固定当前特化并同时保留整段输入线

命名空间为 `MultiplicationBudget.RecordedFlags`。补充研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [LOCAL-FLAG](../../MultiplicationBudget/general-degree/LOCAL-FLAG.md) 关于指定当前前缀和完整提升的量词，衔接 [PROB-PACK](../../MultiplicationBudget/general-degree/PROB-PACK.md) 第 1 节。原文 SHA-256 分别为 `e228fe518b830b337183564375d0b0e1c0f18d9f9537a248fc58f6365ffb57c3` 和 `1d7d10c4a60422fd9f09352e660a5304034136df9673c25d467fdb809177131b`。采用 [LocalFlags](../LocalFlags/README.zh.md) 的估值记录模型。

## 可以固定什么

[Main](Main.lean) 的 `recorded` 接受任意合法的特征零原始路线、时间 $i<n$、保留有理数的估值环 $O$ 和指定的 `Record P i O D`。它给出普通输入次数 $a\ge b$、新枢轴 $z$ 和整数预算 $p,q$，满足
$$
  \ell(D,a,b,z)+p+q\le c_i .
$$
普通选择本身同时具备 `Selection` 与 `complete` 见证。令 $\beta=\min(b,z-a)$，$A$ 为不超过 $\beta$ 的旧正枢轴。存在 $F\subseteq A$，至多剔除 $p$ 项。每个 $x\in F$ 均有自己的 $G\subseteq A$，至多剔除 $q$ 项。每个 $y\in G$ 与 $x$ 组成的特选对均有独立的 `complete` 见证，新枢轴可以随两项变化。

## 提升中的一致性

[Readings](Readings.lean) 用真实槽位的全部枢轴坐标记录 `Leading`。当前扩张 `Above` 固定上游约定的前缀数据，因此保留时间不超过 $i$ 的所有已有空间记录，并保留此前两输入的有序主元。`Preserves.trans` 对后续选择继续有效。

[Choice](Choice.lean) 的 `Choice.realize` 对每个允许的输入对给出单个估值环 $B$。该环保留上述前缀，在原始两个输入槽位上实现指定次数，允许整体对调。`Degree` 核对归一化多项式的每一行及主元单位性。[Continuation](Continuation.lean) 以同一个 $B$ 从时刻 $i+1$ 构造一直延续到 $n$ 的记录序列，每一步保留两个实际输入的有序读数，增添恰一个新枢轴。本次所选两次数之和一直保留到终点，即使它在选择之前就是旧枢轴。

各允许对共用当前 $O$ 和旧记录。后续估值环 $B$ 及整段延续可随本次选择而变，量词并未要求不同选择在同一条延续上同时成立。
## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/RecordedFlags/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、20 个 CutRanks、19 个 LocalFlags、19 个 ProjectiveSections、29 个 ReverseBounds、22 个 Specialization、43 个 TaperedConstruction、31 个 Variations，再通过[公共校验器](../verify_package.py) 检查本包。上游 218 个模块及本包 6 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。本次作者复验从空目录编译全部模块。本包 6 个模块和上游 0 个模块当次逐一重放，上游其余 218 个模块对照此前已逐一重放的空目录构建（LocalFlags 的 19 个、Packing 的 180 个、ProjectiveSections 的 19 个）。逐项核对工具链、源码、重放记录及新旧 .olean、.olean.private、.olean.server、.ir、.ir.sig 的字节摘要。上游模块名到各后缀文件摘要的映射 SHA-256 为 `2752e9f98f25c8ce991fad49bcec0495a3d36c9f997109b0d1d6b63e37f75a83`。上列公开命令会重新执行全部重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 52 条局部声明，含 28 条定理常量及 19 条源码具名证明。52 条依赖 `Classical.choice`、`Quot.sound`、`propext`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|6 个 Lean 源与 check.py 的文件名到摘要映射| `a0a7e7a4aa014962f6cdcc786b6d08696d4512da0cf59875b671f879415f6b90` |
|218 个上游模块名到摘要映射| `904b098472c237166fc049e4522b349a559a2f19e8141ecc5af60eea3dfe7d95` |
|check.py| `0eafdd3c0b5e155c3628944cf0ccc87ac22949753d5c8ea56f0ddb08274279ea` |
|[AUDIT.json](AUDIT.json)| `25e6f91bc0632e9600c1b354dc194095ad066199deb99c13390ba633e5ea6946` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `d6a6d16bb6748733053d4c68b5d4528b3058b4d306d2293786929c10cfc57591` |
|可用 --report 复算的逐项记录| `b93255ee389aaa22417c5e7a2de26ad399a58cfbe889ec56b243e5ac75a746a8` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
