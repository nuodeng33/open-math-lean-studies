# 第五章 · 一般预算的精确首项

命名空间为 `MultiplicationBudget.SharpLimits`。研究来源为提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [PROB-PACK](../../MultiplicationBudget/general-degree/PROB-PACK.md) 第 2 至 6 节，原文 SHA-256 `1d7d10c4a60422fd9f09352e660a5304034136df9673c25d467fdb809177131b`。上游的特化、频率分散、有限条件抽样分别见 [Specialization](../Specialization/README.zh.md)、[Packing](../Packing/README.zh.md)、[Pools](../Pools/README.zh.md)。真实下构造来自 [TaperedConstruction](../TaperedConstruction/README.zh.md)。

## 原模型的结论

令 $T=\log_2m$。[Obstruction](Obstruction.lean) 的 `identity` 证明，对任意实数 $c<1$、所有充分大的 $m$、每个整数 $r\ge m^2-cm^2/T$，存在非零有理多项式 $q$，它在全部实际 $m$ 门、度数恰为 $r$ 的输出系数向量上消失。$q$ 可随 $m,r$ 变化。允许任意中间高次和抵消。

[Main](Main.lean) 的 `not_dense` 给出同次实欧氏闭包障碍。`real_limit`、`algebraic_limit` 与 `gap_small` 分别证明
$$
 \frac{(m^2-d(m))T}{m^2}\longrightarrow1,\qquad
 \frac{(m^2-D(m))T}{m^2}\longrightarrow1,\qquad
 g(m)=D(m)-d(m)=o(m^2/T).
$$
`limit` 和 `equivalent` 也适用于逐点夹在 $d$ 与 $D$ 之间的任意自然数序列。这里只计算首项，尚不能给出第二项余量的阶。第 6 节的有理障碍直接使用上游构造的分布。第 1 至 5 节面向任意给定实权分布及常数的独立命题应另行核验。

## 整数宽度与逐层损失

[Timing](Timing.lean) 沿用先选 $h\ge12$、再取 $t=\lceil T/(16h^2)\rceil$ 的尺度。记 $C_h$ 为 [Packing](../Packing/Scale.lean) 的卷积阈值系数。取定正整数 $j$ 使 $256C_h\le2^j$，再取整数 $R\ge8$，满足
$$
 b=1+4/R,\qquad (b^3)^{2^j}\le2.
$$
对充分大的 $t$，取 $q$ 使 $128\cdot2^q\le t<256\cdot2^q$。于是 $2^{j+q}\ge C_ht$。设
$$
 H=4h,\quad w=2^{5h^2 t},\quad K=32h\cdot512 R^j,\quad
 z=\left\lfloor\frac m{K4^q}\right\rfloor,\quad a=3^q z,\quad
 S=R^j 4^q\cdot512 z .
$$
[Seeds](Seeds.lean) 利用 $2^{16h^2t}\le2^{16h^2}m$ 和任一固定倍数的 $t^3$ 最终小于 $2^t$，证明 $z\ge w^2(2u)R$，其中 $u=2^{j+q}\cdot8(H+1)$ 是最早阶段预留的检验坐标数。[Widths](Widths.lean) 与 [Margins](Margins.lean) 使用 $(6/4)^q,(9/8)^q\to\infty$ 和 $m<2K4^qz$，分别保证 $2Rf\le a$ 与
$$
 \big(m^2+4m+1-r\big)(1+3(H+1))<a^2.
$$
$f$ 为可用门的费用上界。门数按 $4S$ 预留，由 $32hS\le m$ 可知上游提供的门数足够。

[Initial](Initial.lean) 的前 $j$ 层从虚拟宽度 $S$ 起，每层除以 $R$。接受和重复索引引起的两项损失均不超过 $b$，第 $\ell$ 层的逐点因子 $c_\ell$ 满足 $b^3 c_\ell\le (b^3)^{2^\ell}$。[Geometric](Geometric.lean) 的后 $q$ 层每层取前层宽度的 $3/4$，全为整数。下一层因子可取 $32 c_\ell^2$，因此
$$
 32c_{j+q}\le64^{2^q},\qquad N_{j+q}=512a.
$$
两段均维持已用门数加当前宽度三倍至多 $4S$。该几何缩减绕过原文等宽层的链分解。最后再接宽度 $32a,2a$ 的两个互异父索引层，取两层接受因子均为 8。[Resources](Resources.lean) 将最终因子控制为 $C=2^t$。

[Mass](Mass.lean) 与 [Tail](Tail.lean) 取
$$
 B_0=8/2^{12ht},\qquad \rho=1/(m^2 2^{12ht})
$$
证明 $(r+1)\rho\le B_0$、$1\le B_0 w^4$、$1\le\rho w^8$ 及
$$
 2CB_0\le1/4,\qquad ((2a)C)^{2(H+1)}\rho^H\le1/4.
$$
[Scheme](Scheme.lean) 将这些显式参数代入 `Pools.blocked`，完成首项所需的秩矛盾。所有常数先于预算选定，证明不依赖单个实纤维的正则性，也未以等长层的计数或未形式化的数值实验为前提。

## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/SharpLimits/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、20 个 CutRanks、34 个 Packing、32 个 Pools、29 个 ReverseBounds、22 个 Specialization、43 个 TaperedConstruction、31 个 Variations，再通过[公共校验器](../verify_package.py) 检查本包。上游 246 个模块及本包 15 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。本次作者复验从空目录编译全部模块。本包 15 个模块和上游 0 个模块当次逐一重放，上游其余 246 个模块对照此前已逐一重放的空目录构建（Packing 的 214 个、Pools 的 32 个）。逐项核对工具链、源码、重放记录及新旧 .olean、.olean.private、.olean.server、.ir、.ir.sig 的字节摘要。上游模块名到各后缀文件摘要的映射 SHA-256 为 `87a349df750b10d278e82cf82f95e0753a7ba7d41f14482bcbe6ff7fa1961252`。上列公开命令会重新执行全部重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 168 条局部声明，含 139 条定理常量及 59 条源码具名证明。138 条依赖 `Classical.choice`、`Quot.sound`、`propext`，23 条依赖 `propext`，7 条不依赖公理。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|15 个 Lean 源与 check.py 的文件名到摘要映射| `0164a3abedb54609be670867b532765bc37888e9df702abbdab9170520464ccf` |
|246 个上游模块名到摘要映射| `3edbaca0585cafdfb709dbc8b0f5b5f3dbb5ee48e22989ed98b31611ed08096a` |
|check.py| `66141fe7631c75c5bbdc0a9cd194b1e5e7e81984e95d49895b6abae93430d492` |
|[AUDIT.json](AUDIT.json)| `0f27a27346d224d25c67de7b73dc6bf0a455b824ff3980b985c816a7b87198d3` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `0fce69422c159e7ea28c275a9a39c9192823c9e6d7377dca556a595eb3130302` |
|可用 --report 复算的逐项记录| `ef811a2d130d30c579a14e3ee7dc13d3f1616a764b77c2fedfd8cbe898cf8e22` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
