# 第五章 · 由原始旧枢轴支付端部重叠与未来偏差

命名空间为 `MultiplicationBudget.StableProfiles`。本包处理研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [COST-STABILITY](../../MultiplicationBudget/general-degree/COST-STABILITY.md) 第 1 至 3 节中的有限配对估计。原稿 SHA-256 为 `8d5e67e854285f30107ada2832ae5d915e541b8912afba5e3f17493a9d151558`。上游使用 [LocalFlags](../LocalFlags/README.zh.md) 与 [ReverseBounds](../ReverseBounds/README.zh.md)。

## 所选子列

[Sample](Sample.lean) 以原程序的时间为指标，保存每个被选门 $i$ 的完整旧枢轴集 $D_i$、较大输入次数 $a_i$、新枢轴 $z_i>a_i$ 和实费用 $c_i$。只要求新枢轴不在 $D_i$、所有较早被选枢轴都在 $D_i$、费用至少为上游 `cost`。[Main](Main.lean) 的 `of_ordinary` 从 `Selection` 和任意 $c_i\ge\ell_i$ 得到此接口，中间未选门仍可参与费用。$a_i=0$ 和 $z_i>2a_i$ 均包含在内。

沿用原稿的 $x_i,y_i,\rho_i$，置 $h_i=\min(x_i,1-x_i)$、$I_i=(y_i-h_i/32,y_i]$、$F=\sum_i\rho_i$、$B=\sum_i{\bf1}_{I_i}$。记
$$
 E_{ij}=\int \rho_i\rho_j,\quad
 D_{ij}=\int\rho_i|\rho_j-E_{ij}|,\quad
 S_i=c_i-2\sum_{j<i}E_{ij},\quad
 Q_i=\#\{j:|y_j-y_i|\le2\}.
$$
[Totals](Totals.lean) 与 [Future](Future.lean) 在不加平坦性假设时证明
$$
 S_i\ge0,\qquad \sum_iS_i\le\sum_i c_i+N-\int F^2,\qquad
 \int B^2\le N+\sum_i S_i,\qquad
 \sum_i\sum_{j>i}D_{ij}\le\sum_i(S_i+2h_iQ_i).
$$
最后一式统一估计每个门的未来密度。由此转到过去密度时仍需控制 $F$ 与常数的偏差。

## 两种局部权重

[Price](Price.lean) 先把费用测试中的 $z$ 截到 $\min(z,2a)$，此举保留全部低行收费。对旧集合上未选枢轴赋权零，将单项与双项检验转入 `Affordable.bound`。每对中只选一端也适用。

[RimPrice](RimPrice.lean) 以 $E_{ij}+|I_i\cap I_j|$ 为权重。低枢轴 $z_j\le a_i$ 不与 $I_i$ 相交。高枢轴 $w=z_j=a_i+v>z_i$ 若带低伙伴 $v$，则 $4a_iv\le w^2$ 给出 $E_{iv}\le y_j-y_i$。若两端部区间相交长度为正，$y_j-y_i<h_j/32$，且交长至多 $h_j/32$。两项一起由 $2E_{ij}\le(2+x_i+x_j)/2$ 留下的余量支付。因此所有宽度可同时求和。

[DevPrice](DevPrice.lean) 的权重为
$$
 E_{ij}+\tfrac12 L_{ij}-h_i{\bf1}_{|y_i-y_j|\le2},\qquad
 L_{ij}=\begin{cases}
 2\min(E_{ij},1-E_{ij}),&x_i\ge1/2,\\
 D_{ji},&x_i<1/2.
 \end{cases}
$$
[Deviation](Deviation.lean) 围绕常数 $0,1,1/2$ 分别估计绝对偏差。两支均有 $D_{ji}\le L_{ij}$。宽门的低枢轴重叠至多 $h_i$，故低端权重不超过 $h_i$，高端权重不超过 $1-h_i$。窄门利用 $D_{ji}\le1-2E_{ij}+2x_i$，使每项权重都至多 $1/2$。按时间交换求和即可得到上列未来偏差界。
## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/StableProfiles/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、20 个 CutRanks、19 个 LocalFlags、19 个 ProjectiveSections、29 个 ReverseBounds、22 个 Specialization、43 个 TaperedConstruction、31 个 Variations，再通过[公共校验器](../verify_package.py) 检查本包。上游 218 个模块及本包 13 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。本次作者复验从空目录编译全部模块。本包 13 个模块和上游 0 个模块当次逐一重放，上游其余 218 个模块对照此前已逐一重放的空目录构建（LocalFlags 的 19 个、Packing 的 180 个、ProjectiveSections 的 19 个）。逐项核对工具链、源码、重放记录及新旧 .olean、.olean.private、.olean.server、.ir、.ir.sig 的字节摘要。上游模块名到各后缀文件摘要的映射 SHA-256 为 `2752e9f98f25c8ce991fad49bcec0495a3d36c9f997109b0d1d6b63e37f75a83`。上列公开命令会重新执行全部重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 196 条局部声明，含 137 条定理常量及 96 条源码具名证明。172 条依赖 `Classical.choice`、`Quot.sound`、`propext`，18 条不依赖公理，6 条依赖 `propext`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|13 个 Lean 源与 check.py 的文件名到摘要映射| `1fc6aff206c1f626a8db99808063bd52a5c0dfead097202c446317627a817d52` |
|218 个上游模块名到摘要映射| `904b098472c237166fc049e4522b349a559a2f19e8141ecc5af60eea3dfe7d95` |
|check.py| `0eafdd3c0b5e155c3628944cf0ccc87ac22949753d5c8ea56f0ddb08274279ea` |
|[AUDIT.json](AUDIT.json)| `e5ef36c21213253ac7d6c1ea417fd80335bc8f444b0346fd8dabe68114117d04` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `358b02340c360a34399ca6fabed0987e76f7dbede8d52784569efa395d0ed39a` |
|可用 --report 复算的逐项记录| `7ddfa675c18d99e92b719427d749c855e0e716561aa19e38bb21a4981f121a9c` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
