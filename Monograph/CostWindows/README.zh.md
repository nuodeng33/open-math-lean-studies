# 第五章 · 在两道时间切口间恢复候选门数

命名空间为 `MultiplicationBudget.CostWindows`。对应研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [SECOND-TERM](../../MultiplicationBudget/general-degree/SECOND-TERM.md) 第 3 节式 (9) 和 [ROLLING-POOLS](../../MultiplicationBudget/general-degree/ROLLING-POOLS.md) 第 2 节的候选门阈值。两稿 SHA-256 分别为 `6773bcf8b9aa11b0f1253c1bab3fbb1e498c7ebbd0c055436cc5c97a586840ea` 和 `2c6de609ba958997f2aa21ca42a68f9c1828133337cf9d1f07a671c95a0a2592`。上游为 [CostTransport](../CostTransport/README.zh.md)。

## 有限子族的费用

令 $P$ 为已选普通门，费用为 $\ell_i$。[Support](Support.lean) 允许任意有限测度的可测集 $A$ 包含所选各密度的非零位置，包括原稿所用的闭窗口之并。[Expanded](Expanded.lean) 证明对任何子族 $Y$ 及相应支撑 $B$，
$$
 \mathcal R(Y,B;\ell)
   =\sum_{i\in Y}(\ell_i+2-2K)+K^2|B|
   \ge |Y|.
$$
等号左侧与稳定性定理中的平方误差定义相等。此式不预设相对误差小。

## 两个切口

[Barrier](Barrier.lean) 的 `barrier_of_rank` 取指定时刻的实际旧枢轴集和第 $D$ 大正枢轴 $M$。在此以前超过 $M$ 的已选门少于 $D$。假设后续已选门费用小于 $D$，则各门旧集至少含 $D$ 个不小于 $M$ 的枢轴，因而 $a_i\ge M$ 且 $z_i-a_i\ge M$。这使其密度非零处严格大于 $\log_2M$。证明同时覆盖 $z_i>2a_i$。

[Middle](Middle.lean) 对切口 $i,j$ 及对应的 $M,M'$ 各去掉少于 $D$ 项，保留窗口 $[i,j)$ 内的子族 $Y$，取
$B=A\cap(\log_2M,\log_2M']$。
其余幸存门的支撑完全在 $A\setminus B$ 内，包括两阈值重合的情形。[Split](Split.lean) 用其非负费用和每个剔除项最多 $2K$ 的代价得到
$$
 \mathcal R(Y,B;c)
 \le\mathcal R(P,A;\ell)+4KD+\sum_{i\in P}(c_i-\ell_i),
$$
其中每个 $c_i\ge\ell_i$。[Main](Main.lean) 的 `localized` 同时返回支撑与门数损失上界。

## 排除候选不足

给定 $K\ge1$ 和 $0<\theta\le2$，$W$ 为完整可用窗口，包含此时间段内的所选普通门。设其中所选数为 $N'$。若
$$
 4N'\ge3|W|+8D,\qquad
 \mathcal R(P,A;\ell)+4KD+\sum_{i\in P}(c_i-\ell_i)
 \le(\theta/3616)^4\,\frac{3|W|K}4,
$$
则 `qualified` 给出 $W$ 中至少 $\theta|W|/8$ 个门满足
$2-\theta<c_i/K<2-\theta/2$。证明对 $Y$ 使用开区间误差界，均匀质量为 $\theta/4$，误差至多 $\theta/16$，又有 $4|Y|\ge3|W|$。这是一条有限充分条件。流程中各尺度如何达到条件、如何控制其余窗口的代价，仍须由采样和渐近估计接续。
## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/CostWindows/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、12 个 CostFlatness、13 个 CostTransport、20 个 CutRanks、19 个 LocalFlags、19 个 ProjectiveSections、29 个 ReverseBounds、22 个 Specialization、12 个 StableProfiles、43 个 TaperedConstruction、31 个 Variations，再通过[公共校验器](../verify_package.py) 检查本包。上游 255 个模块及本包 8 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。本次作者复验从空目录编译全部模块。本包 8 个模块和上游 0 个模块当次逐一重放，上游其余 255 个模块对照此前已逐一重放的空目录构建（CostFlatness 的 12 个、CostTransport 的 13 个、LocalFlags 的 19 个、Packing 的 180 个、StableProfiles 的 12 个、ProjectiveSections 的 19 个）。逐项核对工具链、源码、重放记录及新旧 .olean、.olean.private、.olean.server、.ir、.ir.sig 的字节摘要。上游模块名到各后缀文件摘要的映射 SHA-256 为 `3838a2fa15c5a3bb50b75681d1ea4b654c2ee9e27de922e32b23391aa2abd125`。上列公开命令会重新执行全部重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 72 条局部声明，含 49 条定理常量及 25 条源码具名证明。67 条依赖 `Classical.choice`、`Quot.sound`、`propext`，4 条依赖 `propext`，1 条依赖 `Quot.sound`、`propext`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|8 个 Lean 源与 check.py 的文件名到摘要映射| `8148c2628c75d2256d635d2640307a5e8a6dc41be62c757efcd6effd201ce413` |
|255 个上游模块名到摘要映射| `9bda783cc896ff2484742eb5120efc9c8c75fcffd4f8915dc3eabd82370443e8` |
|check.py| `0865166ad5491cb429b34d0c0bac0f35c85a5bc26407ca2406961004ccad25ff` |
|[AUDIT.json](AUDIT.json)| `987601c7301d78ce8fa0bc8ea24cc1f3cac9f71267d5c64303baa887ccc57ea4` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `1d011231dd1e06f4c2a69bb454f7e2545b1b2863da50797a76fa07d0cf83c0a3` |
|可用 --report 复算的逐项记录| `45baa1940ac3a95c5b38e984e6b183de30de48c0a671d78f02072d9f43cae47f` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
