# 第五章 · 近平坦密度与时间次序的费用估计

命名空间为 `MultiplicationBudget.CostFlatness`。对应研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [COST-STABILITY](../../MultiplicationBudget/general-degree/COST-STABILITY.md) 第 1 至 3 节，原文 SHA-256 为 `8d5e67e854285f30107ada2832ae5d915e541b8912afba5e3f17493a9d151558`。所选门、费用和旧枢轴的接口见 [StableProfiles](../StableProfiles/README.zh.md)。

## 原始误差条件

对非空的所选门集合，令 $N$ 为其基数，$F=\sum_i\rho_i$，$A$ 为几乎处处包含非零密度的任意可测集。给定 $K\ge1$，置
$$
 R=\sum_i c_i+2N-\int F^2+\int_A(F-K)^2,\qquad
 \sigma=\frac{R}{NK},\qquad u=\sqrt{\sigma},\qquad \Delta=uNK.
$$
[Original](Original.lean) 的 `Test` 要求最后一个积分有限且 $\sigma\le1$。这是为排除 Lean 在积分不存在时给出的实数默认值。支撑和 $A$ 都不需要连通。[Area](Area.lean) 从
$K^2{\bf1}_A\le{\bf1}_A(F-K)^2+2KF$
得到 $A$ 的测度有限且至多 $3N/K$。

## 全部常数

[Main](Main.lean) 的 `flatness` 和 [Height](Height.lean) 证明
$$
 \sum_i S_i+N+\int_A(F-K)^2\le R,\qquad
 \int F^2\le3NK,\qquad \int_A F|F-K|\le2\Delta .
$$
记 $B=\sum_i{\bf1}_{I_i}$ 为上游短区间的叠加，$e={\bf1}_A|F-K|$。因 $\int B^2\le R$ 且 $KB\le(F+e)B$ 几乎处处成立，分别用 $2ufg\le u^2f^2+g^2$ 得到
$$
 \sum_i h_i=32\int B\le128Nu .
$$
[Window](Window.lean) 与 [LocalCount](LocalCount.lean) 以 $(y_i-4,y_i+2]$ 覆盖所有邻近门的支撑。对窗口内的 $t$，取 $k=\lfloor y_i+2-t\rfloor\in\{0,\ldots,5\}$，则 $t+k-2\in(y_i-1,y_i]$，该点的密度至少为 $1/2$。用六个平移的总密度控制全部窗口，[Tolls](Tolls.lean) 对任意 $0\le w_i\le1$ 给出
$$
 \sum_iw_iQ_i\le 6K\sum_iw_i+24\Delta,\qquad
 \sum_i h_iQ_i\le792\Delta,\qquad
 \sum_{i<j} D_{ij}\le1585\Delta .
$$

[Centered](Centered.lean) 在每个门上用总场减去本门和未来门，得到较早门的密度 $F_{<i}$。以 $K$ 为中心比较总场及其在本门的加权平均。两者的总误差均由 $\int Fe$ 控制，自身密度和平均均在 $[0,1]$。由 [Deviation](Deviation.lean) 得到原稿式 (9) 的显式版本
$$
 \sum_i\int \rho_i\left|2F_{<i}-c_i\right|\le3181\Delta .
$$
测度耦合及区间端点误差在此估计之后处理。
## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/CostFlatness/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、20 个 CutRanks、19 个 LocalFlags、19 个 ProjectiveSections、29 个 ReverseBounds、22 个 Specialization、12 个 StableProfiles、43 个 TaperedConstruction、31 个 Variations，再通过[公共校验器](../verify_package.py) 检查本包。上游 230 个模块及本包 13 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。本次作者复验从空目录编译全部模块。本包 13 个模块和上游 0 个模块当次逐一重放，上游其余 230 个模块对照此前已逐一重放的空目录构建（LocalFlags 的 19 个、Packing 的 180 个、StableProfiles 的 12 个、ProjectiveSections 的 19 个）。逐项核对工具链、源码、重放记录及新旧 .olean、.olean.private、.olean.server、.ir、.ir.sig 的字节摘要。上游模块名到各后缀文件摘要的映射 SHA-256 为 `bfa0ee043809540a89bd5469e9f395ac0a869c601ce050e73359a8959bc60ac7`。上列公开命令会重新执行全部重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 120 条局部声明，含 95 条定理常量及 65 条源码具名证明。110 条依赖 `Classical.choice`、`Quot.sound`、`propext`，8 条依赖 `propext`，2 条依赖 `Quot.sound`、`propext`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|13 个 Lean 源与 check.py 的文件名到摘要映射| `716d3c07ff0d70c915e19466af0d7e8cf0e357c608f072ff05ca675ad561bfbe` |
|230 个上游模块名到摘要映射| `32a9575b9be86f1faeb2690bba5ab4221d310999a9b4595d395444a1bfca7a96` |
|check.py| `0a1284ddccda9fc0aa3982684914a65279a2d0aa64cda4fe603c74f9f322395e` |
|[AUDIT.json](AUDIT.json)| `a718461689070fac2897980efdf4df65ac0c26b800e3d36c5191680e54ce1845` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `b69ead4f5ab7d9e327fb16fdb97279ded72017448a3069c3fc743f6a029988e4` |
|可用 --report 复算的逐项记录| `7e77909541c99d651eb583eecf6fefa5478d1fd76077ffedfb18dcb266e06b46` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
