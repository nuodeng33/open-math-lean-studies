# 第五章 · 可逐门延伸的枢轴选择与切口约束

命名空间为 `MultiplicationBudget.Specialization`。基线取研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [PROB-PACK](../../MultiplicationBudget/general-degree/PROB-PACK.md) 第 1 节，SHA-256 `1d7d10c4a60422fd9f09352e660a5304034136df9673c25d467fdb809177131b`。以 [Variations](../Variations/README.zh.md) 中的真实导子像秩计费，直接在特征零域及其赋值子环中给出选择和延伸。全程允许中间高次项抵消。

## 可供后续抽样使用的结论

[Main](Main.lean) 的 `necessary` 从实际输出不存在非零有理恒等式的假设 `NoIdentity m r` 出发，得到同一系数独立点、有效门数 $n\le m$、原始寄存器空间和枢轴、费用 $c_i$、全体门子集上的能量界及 `Branches`。设 $H(n)=n^2+4n+1$，则 $r+\sum_{i<n}c_i\le H(n)$。门按零起算，执行门 $i$ 前有 $i+2$ 个枢轴。

- 每个原始前缀都是一个可达状态。任意可达状态可延伸到之后任意前缀，并保留已有枢轴。集合包含次数零。
- 在门 $i$ 前的任意可达集合 $D$，先给出非空 $F\subseteq D$。对每个 $x\in F$ 再给出非空 $G_x\subseteq D$，且
  $$
  (|D|-|F|)+(|D|-|G_x|)\le c_i .
  $$
  对每个 $y\in G_x$ 都可延伸到包含 $D$ 和 $x+y$ 的下一状态。允许所选和已在 $D$ 中，也允许两个输入相同。因而后续选择可依赖全部前史。
- 对 $k+l=n$，取切口 $k$ 处任意可达的 $D$。对每个 $i\le k$ 令 $c=\sum_{j<i}c_j$，则存在整数次数集合 $A$ 同时满足
  $$
  (k+2)(2l+1)+r+c\le(k+2)|A|+H(n),\qquad
  |\{z\in D+A:z>r\}|+r+c\le H(n).
  $$
  此处反向乘子空间计入直接读出方向，故有 $2l+1$ 个槽。取 $i=0$ 即可去掉前缀费用。对 $S\subseteq D$ 全部大于 $r$ 的情形，[Constraint](Constraint.lean) 直接给出 $|S+A|+r+c\le H(n)$。

## 不依赖复射影簇的选择证明

固定赋值子环 $O\subset K$ 和导子子空间 $S$。[Base](Base.lean) 取 $O$ 中被 $S$ 中所有导子消去的子环 $R$，令 $I$ 为 $R$ 中落在 $O$ 的非单位理想内的元素。$I$ 包含于 $R$ 的 Jacobson 根。允许换成包含 $R$ 且使 $I$ 仍为非单位的任意赋值子环。这里只要求保留已冻结系数所需的整性及消失条件。

对有限坐标族 $x_j$，记其 $R$ 张成为 $M$。坐标 $j$ 可选，意指在某个允许的赋值子环中可用 $x_j\ne0$ 归一化，使所有比值整且更高位置的比值均为非单位。令 $H_0$ 为可选坐标的 $R$ 张成。[Flag](Flag.lean) 证明若 $d\in S$ 在被选坐标上为零，则在全部坐标上为零。

1. 若有 $M^{u+1}\subseteq H_0 M^u$，则对 $x\in M$ 非零，乘以 $x$ 保持 $M^u$ 在 $\ker d$ 上张成的非零有限维空间。[Dependence](Dependence.lean) 用有限模上的整性判据得 $x$ 在 $\ker d$ 上整。[Constants](Constants.lean) 利用特征零可分性得 $d(x)=0$。
2. 若没有这样的 $u$，[Powers](Powers.lean) 与 [Reduce](Reduce.lean) 以有限生成元的幂次合并及 Nakayama 引理给出一个非零坐标 $z$，对每个 $u$ 都有 $z^{u+1}\notin(H_0+IM)M^u$。[Chart](Chart.lean) 通过同次清分母构造仿射坐标环及真理想。[Proper](Proper.lean) 将此环包含在一个赋值子环中，使 $M/z$ 全部整且 $H_0/z$ 全部消失。取仍为单位的最高比值就得到可选坐标，矛盾。

[Options](Options.lean) 由此证明可选位置数至少为实际系数变分秩。[Basis](Basis.lean) 的表在枢轴位置具有精确单位矩阵，并在各自枢轴以上只有非单位系数。对第一输入作选择后，冻结第一输入再对第二输入作选择。[Keep](Keep.lean) 保留表和已选首项。[Step](Step.lean) 到两项选完才加入乘积，通过约化次数在乘法下可加，保证新表的枢轴包含所选和。[Choice](Choice.lean) 用两个秩下界合并计费。

## 同一约化上的秩界

[Initial](Initial.lean) 为任意有限维多项式空间和任意赋值子环构造整系数表。对原始前缀可取平凡赋值，恢复原来的枢轴。[Sumset](Sumset.lean) 固定已达前缀的赋值子环，在同一子环上为原切口的乘子空间 $U$ 及 $V_kU+P_r$ 取表，后者包含次数 $0,\ldots,r$ 和全部超出 $r$ 的和。由原始点上的切口界得到上列两式。无需在某个新程序上重算敏感度，亦未假定约化后仍有独立输出。本包不含后续随机抽样及首项极限。

## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/Specialization/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、20 个 CutRanks、29 个 ReverseBounds、43 个 TaperedConstruction、31 个 Variations，再通过[公共校验器](../verify_package.py) 检查本包。上游 158 个模块及本包 23 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 246 条局部声明，含 181 条定理常量及 93 条源码具名证明。240 条依赖 `Classical.choice`、`Quot.sound`、`propext`，6 条依赖 `propext`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|23 个 Lean 源与 check.py 的文件名到摘要映射| `762f11ab5b1c0256d1e75e2e1fbafbb333334f433aa18ffff7f2d878acb0f458` |
|158 个上游模块名到摘要映射| `75ade998702b149540239323efa9a165a0054b6c837c6410b342ca410041346f` |
|check.py| `18b7b3e1778a9123ae9debc87b7dda1f8136c8c96517ae08fd178c2ef71d13cc` |
|[AUDIT.json](AUDIT.json)| `e90aff616c032d05dc6c16ada6e3dcfcde694282c7f414d5852cce1ae069055a` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `fe2bcd177d867d4a124e3a5c3852bf7fb6f48369184c4d55c95467863e4045ee` |
|可用 --report 复算的逐项记录| `5c2e7c472872c2b37370ad9b7488fb06a0a289c2494c156ad5377daa921e00b9` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
