# 第五章 · 动态选择下的有限样本与差值检验

命名空间为 `MultiplicationBudget.Pools`。研究来源为提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [PROB-PACK](../../MultiplicationBudget/general-degree/PROB-PACK.md) 第 2 至 5 节，原文 SHA-256 `1d7d10c4a60422fd9f09352e660a5304034136df9673c25d467fdb809177131b`。上游为 [Packing](../Packing/README.zh.md) 和 [Specialization](../Specialization/README.zh.md)。

## 有限量词

[Scheme](Scheme.lean) 的 `Scheme.success` 对任意具有 `Branches` 的选择系统、任意按时序排列的可用门和任一非空有限均匀样本空间上的初始标号 $x$ 成立，标号允许重复。只要求其取值在原始前缀中，单点质量不超过 $p$，且指定 $2^d$ 个独立标号之和的单点质量不超过 $\rho$。给定通过下述不等式的层数、宽度和常数，存在可达的终点枢轴集 $D$ 及子集 $A$，满足
$$
  |A|\ge a,\qquad \min A>r\quad(A\ne\varnothing),\qquad
  A\text{ 中不存在 }H+1\text{ 个端点互异且差值相同的有序对。}
$$
这里 $H$ 计入首对之后的比较次数。[Main](Main.lean) 的 `blocked` 将存在性应用到实际的无有理恒等式假设。取上游尺度的 $p=32h/m$ 和 $\rho=1/(m^2 2^{12ht})$。若门数、深度和 $a$ 满足 `blocked` 中的四项约束，`Scale.unavoidable` 迫使上述等差有序对出现，从而导出矛盾。本包的量化不等式由后续渐近构造实例化。

## 允许的前向条件化

[Timeline](Timeline.lean) 在给定时间区间中逐次使用费用上界为 $f$ 的门。空档由原枢轴系统的扩展性质补齐。[Admission](Admission.lean) 以 $n$ 表示本层宽度。普通层每次排除至多 $2f+n$ 倍的源最大原子质量。末两层的排除上界为 $(2f+5n+1)$ 倍，还禁止父标号在同一层复用。所有层都只要求本层产生的和互不相同。设当前最大原子界为 $p_0$，排除数为 $s$。`Room` 要求 $b\ge1$ 和 $b(1-sp_0)\ge1$。

[Sequential](Sequential.lean) 在每段已实现历史上选取可接受的有序对，允许可接受集合随全部前史变化。[Transition](Transition.lean) 用有限平均证明，若当前层点名 $q$ 个门，并指定各自的有序对，则乘上任何非负的前史函数后，平均至多是该函数平均的 $(b/N^2)^q$ 倍，$N$ 是源索引总数。[Layer](Layer.lean) 将点名事件求和，在末两层保留父索引互异条件。整个推导没有用未来事件改变过去的接受概率。

## 碰撞及终点检测

[Resilience](Resilience.lean) 对非负检验函数 $\phi$ 作如下比较。任意固定坐标集合 $B$，在其上填入任意值，其余坐标按参考分布独立抽取，要求平均至多为 $b_0 w^{|B|}$。把每个坐标改为两个父坐标之和时，若父索引映射 $p$ 有 $e=|\operatorname{dom}p|-|\operatorname{im}p|$ 次重复，[Collision](Collision.lean) 与 [Mask](Mask.lean) 把受影响坐标数控制在 $|B|+2e$ 以内。[Exchange](Exchange.lean) 用显式对合独立重抽其余坐标。[Moment](Moment.lean) 控制重复次数的指数矩。因此普通层对至多 $v$ 个不同终点的逐点比较因子可由旧的 $c$ 更新为
$$
  b c^2(1+2vw^2/N)^2,
$$
上层须能检验至少 $2v$ 个位置。[Chain](Chain.lean) 编码这些逐层不等式。[Reference](Reference.lean) 保证每次倍增对应初始分布独立卷积次数恰好翻倍。

[Final](Final.lean) 将末两层单独展开，于是每个终点有四个不同的前两层索引。设末层宽度为 $k$，两层费用为 $b_1,b_2$，$C\ge b_2 b_1^2 c^4$。[Small](Small.lean) 检验终点不超过 $r$，只要有一个自由坐标就能用 $(r+1)\rho$ 控制。[Matching](Matching.lean) 检验 $H+1$ 对的差值相等，首对作为基准。每个后续对若尚有一个自由坐标，固定其余坐标便至多允许它取一个值。对全部被固定的四元组或八元组，分别用 $1\le B_0 w^4$ 和 $1\le\rho w^8$。[Avoidance](Avoidance.lean) 在
$$
 (r+1)\rho\le B_0,\quad 2a\le k,\quad k>0,\quad
 2CB_0+(kC)^{2(H+1)}\rho^H<1
$$
及其余计数条件下取得所求特化。这里改用有限平均和对合代替逐棵回溯，不需假设各门在实际分布中独立。

## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/Pools/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、20 个 CutRanks、34 个 Packing、29 个 ReverseBounds、22 个 Specialization、43 个 TaperedConstruction、31 个 Variations，再通过[公共校验器](../verify_package.py) 检查本包。上游 214 个模块及本包 33 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 361 条局部声明，含 236 条定理常量及 106 条源码具名证明。300 条依赖 `Classical.choice`、`Quot.sound`、`propext`，35 条不依赖公理，20 条依赖 `propext`，4 条依赖 `Quot.sound`、`propext`，2 条依赖 `Quot.sound`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|33 个 Lean 源与 check.py 的文件名到摘要映射| `680a75cd4712044b552c6fbedf23f62b4fdeb81e912bfd1e1c28cb58c27c1a18` |
|214 个上游模块名到摘要映射| `1638221707500807afec187fceb082eab9210a8e939c55338a69fd353911b1d8` |
|check.py| `fe04e5f38064b2245fe11a510a3332635999746a233c094fd1fdc9f11978aa93` |
|[AUDIT.json](AUDIT.json)| `b2d1465b5cdc770dacc96543ce6b63ba129077680f86127e3367b4d1216744d8` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `085d183f7cd57e6f5f0666baf8401f8343f8101ef4c51a41372de1c195aaa0e2` |
|可用 --report 复算的逐项记录| `f5ebc5eb9143f82314d17e183030018bf597aaa3b9d7d0310ccd37f85d74c657` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
