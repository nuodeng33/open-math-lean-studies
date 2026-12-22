# 第五章 · 任意门子集的能量与原模型缺口量级

命名空间为 `MultiplicationBudget.Variations`。以研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [ENERGY](../../MultiplicationBudget/general-degree/ENERGY.md) §§1–3 和 [ROBUST-GROWTH](../../MultiplicationBudget/general-degree/ROBUST-GROWTH.md) §§1–5 为基线。两稿 SHA-256 分别为 `f63cc19a52fc9f9d86d8752b6b25c514865500435ac783b62cc0ee09f4589177` 和 `825627097a82d295806f0c0e467e6acf5d5c18a1c1355e2f35b5ccfd3a3a36b6`。独立输出与记录基思路来自原稿所引 A. Khan。前向构造来自 [TaperedConstruction](../TaperedConstruction/README.zh.md)。

## 结果

记 $T=\log_2m$，$\lambda=\log_2(3/2)$，$s=2+18/\lambda$，$c_0=1/(16s)$。[RobustGrowth](RobustGrowth.lean) 的 `obstruction` 对任意 $c<c_0$、所有充分大预算 $m$、所有 $r\ge m^2-cm^2/T$ 给出非零有理多项式，在**至多 $m$ 次乘法且恰好 $r$ 次**的全部实际实输出系数上恒为零。允许中间次数超过目标并随后抵消。

[Main](Main.lean) 的 `robust_growth`、`algebraic_growth` 和 `order` 分别对实边界 $d$、代数边界 $D$ 以及夹在两者之间的任意序列 $a$ 证明

$$
 c_0\le\liminf\frac{(m^2-a(m))T}{m^2}
 \le\limsup\frac{(m^2-a(m))T}{m^2}\le1,\qquad
 m^2-a(m)=\Theta(m^2/T).
$$

`deficit_theta` 专用于 $\Delta=m^2-d(m)$。这里求的是相对 $m^2$ 的缺口，$D-d$ 需另算。本包的下界常数尚不足以断言极限为一或给出原模型第二项。

## 原始程序和变分

[Route](Route.lean) 只去掉冗余乘积。寄存器空间 $V_i$ 从 $\langle1,X\rangle$ 起步，门从零编号，$B_i=f_i g_i$ 属于 $V_{i+1}$，两因子属于 $V_i$，$\deg f_i\ge\deg g_i$。独立实输出的域点由 [ReverseBounds](../ReverseBounds/README.zh.md) 提供。[CutRanks](../CutRanks/README.zh.md) 给出特征零域导子的延拓和系数满变分。

[Freeze](Freeze.lean)、[Charges](Charges.lean) 和 [Budget](Budget.lean) 直接使用导子空间的余维。先固定前 $i$ 门两个输入的全部系数，记此时 $f_i$ 的变分像为 $U_i$，再固定 $f_i$ 得 $g_i$ 的变分像 $W_i$。定义
$$
 c_i=2(i+2)-\dim U_i-\dim W_i.
$$
这些数用实际像秩计算。证明只需变分余维的望远镜求和，未用原稿的相对超越次数作为判据。若额外固定一批标量 $\Gamma$，则各门增费之和至多 $|\Gamma|$，同一标量可以依赖多个后续门。以 $n\le m$ 记有效门数，$H(n)=n^2+4n+1$。[TangentCut](TangentCut.lean) 允许前缀按上述 $c_i$ 精确计费，并得 $r+\sum_{i<n}c_i\le H(n)$。

## 任意子族和移位独立性

[Degrees](Degrees.lean) 逐门取新枢轴 $z_i$，[Forced](Forced.lean) 证明次数超过所选输入的行以及因抵消必须强制的行均受 $c_i$ 控制。[Subset](Subset.lean) 沿原时间次序，只为选中的门累计密度。未选门的枢轴仍保留在寄存器空间内。[Energy](Energy.lean) 的 `estimate` 由真实的无恒等式假设出发，给出同一域点、实际程序、总费用和对所有 $I\subseteq\{0,\ldots,n-1\}$、$0<d_0\le M$、$z_i\le M$ 对 $i\in I$ 成立时的

$$
 \frac{\max(|I|-d_0,0)^2}{\log_2 M-\log_2 d_0+2}
 \ \le\ \sum_{i\in I}(c_i+1).
$$

[Growth](Growth.lean) 证明一旦已有 $N$ 个次数至少 $L>0$ 的枢轴，费用小于 $N$ 的门必满足 $\deg f_i\ge L$ 且 $z_i\ge\deg f_i+L$。[Blocks](Blocks.lean) 在可用门中每次取 $9N$ 门，抽出 $6N$ 个乘积为一批，保留足够高的枢轴来分隔下一批。

[Echelon](Echelon.lean)、[Rows](Rows.lean) 和 [PairRows](PairRows.lean) 在两个连续批次中处理任意余维至多 $4N$ 的损失。至少一批只损失 $2N$ 个行位置。[Anchors](Anchors.lean) 按时间顺序挑选移位独立行，即用次数至多 $r$ 的多项式作系数仍独立。[ChooseGate](ChooseGate.lean) 固定这些行和某一落选行所需的系数，用总增费上界挑到该门的变分费用至多 $4N$。[Differentiate](Differentiate.lean) 直接微分落选关系。[Isolation](Isolation.lean) 用次数间隔排除低项，将秩估计限制在所选行中。

[Expand](Expand.lean)、[PairStep](PairStep.lean) 与 [Ladder](Ladder.lean) 对所有允许的子空间把保证的独立族大小 $t$ 提升到 $t+\max(1,\lfloor t/2\rfloor)$。每步使用 $18N$ 个可用门。另一方面切口界限制了最大独立族。[Count](Count.lean)、[Integer](Integer.lean) 和 [Scales](Scales.lean) 将这两种界合并并处理取整。对独立输出且 $m>1$，得到
$$
 m^2\le\big[16(m^2-r)+84m\big](sT+60).
$$
除以 $m^2$ 并取极限便得 $c_0$。

## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/Variations/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、20 个 CutRanks、29 个 ReverseBounds、43 个 TaperedConstruction，再通过[公共校验器](../verify_package.py) 检查本包。上游 127 个模块及本包 32 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 480 条局部声明，含 358 条定理常量及 156 条源码具名证明。436 条依赖 `Classical.choice`、`Quot.sound`、`propext`，22 条不依赖公理，16 条依赖 `propext`，6 条依赖 `Quot.sound`、`propext`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|32 个 Lean 源与 check.py 的文件名到摘要映射| `48891c7f26d7b7ca810024ad287729a3f017913b6e831f57bcb7e5fb4ee254ad` |
|127 个上游模块名到摘要映射| `6a2b1e4cd3c12304a0c777e309060b5a5c4bcc3a94b5923bda9e1c4697284035` |
|check.py| `0df4544e3c260bf4d91fdc56250fe555491223d85a1758e50efd6ae93d716f34` |
|[AUDIT.json](AUDIT.json)| `bff54fbd239abea64e2b82ca8418172feabc3d7f0470950add6a6ca95884eb1c` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `c6bf4d416a2d465483ee57146b71a222f78fe6b3b0e3c2394c9174bd8b0be1af` |
|可用 --report 复算的逐项记录| `f0f5811e9b057b401038ad313116681e6d809ee36806985beb569bc2fe5f20f6` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
