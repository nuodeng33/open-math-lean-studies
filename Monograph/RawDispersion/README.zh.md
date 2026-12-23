# 第五章 · 同一分布适用于任意靠后的前缀

命名空间为 `MultiplicationBudget.RawDispersion`。对应研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [SHIFT-DISPERSION](../../MultiplicationBudget/general-degree/SHIFT-DISPERSION.md) 式 (1) 及紧随其后的任意小参数要求。稿件 SHA-256 为 `68f22593e1c0951cd2543fe93ebad6f7938b8eea0881a96eca377ff41db3ae58`。本包衔接 [Packing](../Packing/README.zh.md) 的定量估计与 [DiffuseObstruction](../DiffuseObstruction/README.zh.md) 的实权卷积。

## 量词与分布

[Main](Main.lean) 的 `uniform` 对每个 $c<1$ 给出 $\delta\in(0,1)$ 和正实数 $C_0,C,\eta$。设 $n$ 充分大，$V_0,\ldots,V_n$ 是特征零域上的无冗余乘法前缀，$y\in V_n$ 的前 $r+1$ 项系数在有理数上代数独立。令
$$
 E=n^2+4n+1-r,\qquad (E+n)\log_2n\le cn^2.
$$
存在有限集合 $S$ 和 $S$ 上处处正的概率权重 $\mu$，同时满足
$$
 \mu(i)\le C_0/n,\qquad
 \sum_{\substack{q\in S^L\\\sum_j q_j=a}}\prod_j\mu(q_j)
 \le n^{-2-\eta}\quad(L\in\mathbb N,\ L\ge C\log_2n,\ a\in\mathbb N).
$$
对每个 $0\le\gamma\le\delta$，同一 $S$ 由 $V_{\lfloor(1-\gamma)n\rfloor}$ 中非零多项式的次数组成，且每个次数至少为四。次数取值为自然数，故负整数处的概率自动为零。[Arbitrary](Arbitrary.lean) 的 `arbitrary` 先给定 $\varepsilon>0$，再选 $0<\gamma<\min(1,\varepsilon)$，直接得到原稿的正枢轴结论。两式均未要求 $y$ 的更高系数消失。

## 证明

由 `Prefixes.route` 将原始前缀整理为按输入次数排列的路线。费用用自然数相减，[Prefix](Prefix.lean) 的 `near` 仅使用
$n^2+4n+1\le E+r$。由 `Packing.Scale.regime` 取得依赖 $c$ 的 $h\ge12$，`Efficient.source` 在 $n-2\lfloor n/h\rfloor$ 处分配标签。取 $\delta=1/h$，用 $n\le2h\lfloor n/h\rfloor$ 和枢轴集合的单调性，即可同时覆盖全部指定前缀。

[Law](Law.lean) 按标签的像集收缩有限均匀样本空间。每个纤维非空，因此权重严格为正。对任意 $L$，按每一项的标签分组，有限求和的乘法公式给出卷积原子的精确等式。此步保留 `Law.powers` 的全部常数，无需近似或舍入。
## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/RawDispersion/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、20 个 CutRanks、11 个 DiffuseObstruction、34 个 Packing、32 个 Pools、29 个 ReverseBounds、14 个 SharpLimits、22 个 Specialization、43 个 TaperedConstruction、31 个 Variations，再通过[公共校验器](../verify_package.py) 检查本包。上游 271 个模块及本包 5 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。本次作者复验从空目录编译全部模块。本包 5 个模块和上游 0 个模块当次逐一重放，上游其余 271 个模块对照此前已逐一重放的空目录构建（DiffuseObstruction 的 11 个、Packing 的 214 个、SharpLimits 的 14 个、Pools 的 32 个）。逐项核对工具链、源码、重放记录及新旧 .olean、.olean.private、.olean.server、.ir、.ir.sig 的字节摘要。上游模块名到各后缀文件摘要的映射 SHA-256 为 `d681036be9c3e6ad2c44d6245ca23beaf9a77c1028118b8b7a8464cd93719b38`。上列公开命令会重新执行全部重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 12 条局部声明，含 12 条定理常量及 5 条源码具名证明。12 条依赖 `Classical.choice`、`Quot.sound`、`propext`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|5 个 Lean 源与 check.py 的文件名到摘要映射| `8879840ef67f36079866fddf63c4a136f5bcc7a33a7e871a65b0e16822796369` |
|271 个上游模块名到摘要映射| `522002d5c1d979dcae068a891138e2955c8628d82d1520bcc150f90713db8fe0` |
|check.py| `2a6d35ce0ca2ac16d52571422667b15894ae358dcbf1f979e44ec2cbbd46b453` |
|[AUDIT.json](AUDIT.json)| `f193f3787b56eed5aec47b4774cb28378309bfdf802fa79a14488ab81a46cfdf` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `9942ab4a18464c531f46fd538503809c234af4761e2110f2e8ef797eb2d32f2e` |
|可用 --report 复算的逐项记录| `c792e00880d9e7287188de90809b38481d7c5316593968fe78d872112edb988f` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
