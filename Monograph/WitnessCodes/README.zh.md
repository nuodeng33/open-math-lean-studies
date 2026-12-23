# 第五章 · 不枚举第二个集合的见证计数

命名空间为 `MultiplicationBudget.WitnessCodes`。对应研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [SUMSET-WITNESSES](../../MultiplicationBudget/general-degree/SUMSET-WITNESSES.md) 第 1、3、4 节，原文 SHA-256 为 `c21c68c387724652669cb3252b5b2510b77cd66be12dd7256e08777d308b0c1f`。上游为 [WitnessSampling](../WitnessSampling/README.zh.md)。

## 同时成立的结论

令 $t=\log_2 n$，$h=\lceil t\rceil$，$r=h^2$，$s\to\infty$。至多 $n$ 个终端位置给出随机整数 $Y_i$。记成功事件为 $G$。对任意 $r$ 个有向位置对，要求 $2r$ 个位置两两不同。选其中 $r_0\le h$ 对作已知差，每个剩余的差均指定为已知差的一个带符号和。假设成功且满足全部指定等式的联合概率至多
$$
 (n^{-2}2^{-s})^{r-r_0}2^{e_n},\qquad e_n=o(rs),
$$
其中 $e_n$ 对所有模式通用。[Patterns](Patterns.lean) 的 `PatternBound` 直接量化选择的下标集，重排到前面与在原位选取等价。每个指定和中同一个已知差的系数为 $0,\pm1$。[Scales](Scales.lean) 的 `Hypothesis` 允许样本空间、分布、位置类型和成功事件随 $n$ 改变。

[Main](Main.lean) 的 `simultaneous` 对任意固定自然数 $k,l$ 证明成功且下述断言失效的概率趋零。对每组由终端值组成的集合 $A$，若 $N=|A|\ge n/t^k$ 且每个非零差的重数至多 $t^l$，则对所有 $N$ 元整数集 $D$ 都有
$$
 N^2\le17|A+D|.
$$
取更大整数幂即涵盖任意固定实数幂及常数因子。`specialize` 还允许与任意附加事件相交，只要求它与成功的联合概率最终有固定正下界。

## 编码与指数

[Locate](Locate.lean) 将上游不交见证的 $2r$ 个端点单射地提升到终端位置。只记录 $h$ 个抽样位置之间的有向边多重集，有序边的可能值至多 $h^2=r$ 个。[Shapes](Shapes.lean) 按每条边的重数匹配两份列表，取一个固定顺序。所需多重集数至多 $\binom{2r-1}{r}\le4^r$。位置允许重值，因此既无需补足为不同整数，也无需记录 $D$ 中任何数值。

[Rank](Rank.lean) 从边的有理关联泛函中选取至多 $h$ 个张成全部边的泛函。[Reach](Reach.lean) 用可达集的示性函数证明任意边的端点都可由选中的边相连。[Signs](Signs.lean) 对每次新增边保留两组互不相交的正负项。因此对每种多重集仅需一次模式估计，与终端值无关。

[Union](Union.lean) 的有限结论只需要 $h\ge3$ 和 $2048h^4M\le N$，其中 $M$ 为非零差重数上界。若位置数至多 $n$，失效事件与成功同时出现的概率至多
$$
 4^r n^{2r}p^{r-h}L,\qquad p=n^{-2}2^{-s},\quad L=2^{e_n}.
$$
[Exponent](Exponent.lean) 逐项消去 $n$ 的幂，得到指数 $2r+2ht-s(r-h)+e_n$。[Margin](Margin.lean) 证明当 $2t\le(1-\beta)hs$、$\beta h\ge4$、$\beta s\ge8$、$e_n\le\beta rs/4$ 时，指数至多 $-\beta rs/4\le-s$。[Powers](Powers.lean) 统一给出对所有合格 $N,M$ 的有限阈值。[Choices](Choices.lean) 同时验证原尺度、$h$ 趋于无穷且至多为 $t$ 的固定次幂并满足 $hs/t\to\infty$ 的尺度、以及 $C>2$ 且 $t/s\to\infty$ 时的 $h=\lceil Ct/s\rceil$。
## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/WitnessCodes/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、20 个 CutRanks、1 个 Packing、29 个 ReverseBounds、22 个 Specialization、43 个 TaperedConstruction、31 个 Variations、6 个 WitnessRows、8 个 WitnessSampling，再通过[公共校验器](../verify_package.py) 检查本包。上游 195 个模块及本包 14 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。本次作者复验从空目录编译全部模块。本包 14 个模块和上游 0 个模块当次逐一重放，上游其余 195 个模块对照此前已逐一重放的空目录构建（Packing 的 181 个、WitnessRows 的 6 个、WitnessSampling 的 8 个）。逐项核对工具链、源码、重放记录及新旧 .olean、.olean.private、.olean.server、.ir、.ir.sig 的字节摘要。上游模块名到各后缀文件摘要的映射 SHA-256 为 `8e55531ddfc312931b5773e840812dc15c4c23d2912e78f87e2eaaaee246fe7e`。上列公开命令会重新执行全部重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 70 条局部声明，含 54 条定理常量及 40 条源码具名证明。60 条依赖 `Classical.choice`、`Quot.sound`、`propext`，6 条不依赖公理，3 条依赖 `propext`，1 条依赖 `Quot.sound`、`propext`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|14 个 Lean 源与 check.py 的文件名到摘要映射| `7116d0049c0cf68aff1b06af63e7ab6ce36e533977f930f6201db5f8958d9421` |
|195 个上游模块名到摘要映射| `2899d0123fb994e78b665f39be2fc32f21c4073a79f67b96403c3717d7202890` |
|check.py| `ce107293e17deec36dfdca8d30cecc86337c8e444349bc333e2a06353830479d` |
|[AUDIT.json](AUDIT.json)| `8a8a2673a6e605a6fe513d1f7854ac50c219ea309761de0e185b233a01ce05a1` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `d7cb6c2e485b00463ab47d6ba2d669e6e1539e288a5f3e8c7729dfe4866380c1` |
|可用 --report 复算的逐项记录| `541c6f3ae1849d026cd3fdb7dc23176d768e22909e7d1dfd67017e660fbfcbee` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
