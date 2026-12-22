# 第五章 · 独立输出、枢轴能量与有界模型的二项渐近式

命名空间为 `MultiplicationBudget.ReverseBounds`。研究稿固定为 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 下的 `MultiplicationBudget/general-degree/`。独立输出与记录基的思路来自原稿所引 Khan 的工作。这里给出由实程序族直接构造域点的证明，并用系数线性泛函处理强制坐标。

## 结论范围

令 $T=\log_2 m$，$V=\log_2 T$，$K=m/T$，$L=m^2/T-m^2V/T^2$。以下三种最大次数均使用原始乘积次数上限 $r$，包括所有辅助门。

- `cappedAll` 要求 **每个** 次数至多 $r$ 的实多项式都可精确求出。低次目标仍可使用上限 $r$。
- `cappedReal` 要求恰好 $r$ 次的实际输出在同次层欧氏稠密。
- `cappedD` 要求这些恰好 $r$ 次的输出不存在非零有理多项式恒等式。

[Capped](Capped.lean) 证明三者确为最大值，满足上述顺序，且后两者分别不超过原始模型的 $d(m)$、$D(m)$。[Restricted](Restricted.lean) 的 `capped_interval`、`capped_two_term` 和 `capped_gap` 无条件给出

$$
 m^2-L-49K^2\le\mathrm{cappedAll}(m)
 \le\mathrm{cappedReal}(m)\le\mathrm{cappedD}(m)\le m^2-L+5K^2
$$

对充分大的 $m$ 成立，故对三者任一个 $a(m)$ 都有

$$
 m^2-a(m)=L+O(K^2)=\frac{m^2}{T+V}+O(K^2).
$$

前向实构造来自 [TaperedConstruction](../TaperedConstruction/README.zh.md)。[Obstruction](Obstruction.lean) 的 `capped_obstruction` 允许任意给定实常数 $C>0$，对所有满足 $b\le C m^2$ 的原始乘积上界 $b$，若 $r>m^2-L+(5+\log_2\lceil C\rceil)K^2$，则存在同一个非零有理多项式在该族的全部恰好 $r$ 次输出上消失。[Main](Main.lean) 和 [Frontier](Frontier.lean) 还有较精细的分母余项界。对正整数 $B$、任意 $\delta>0$，充分大时任意上限 $b\le Bm^2$ 下的独立域点均满足

$$
 r<m^2,\qquad \frac{m^2}{m^2-r}-T-V\le\frac72+\log_2 B+\delta.
$$

因此三种上限等于目标次数的模型，都可取分母余项的上极限界 $7/2$。这里的常数来自对密度截断的直接估计，未使用 [ENDPOINT-LOSS](../../MultiplicationBudget/general-degree/ENDPOINT-LOSS.md) 第 1–3 节中把低次空间整体提前传递的修正，也未得到该稿的 $5/3$。

对原始无次数上限模型，[Main](Main.lean) 的 `necessary_tail` 给出必要条件。若 $\mathrm{NoIdentity}(m,r)$ 且分母余项大于 $7/2+\log_2 B+2A+\delta$，则在某个真正计算出代数独立系数的域点上，最终寄存器空间有超过 $AK$ 个严格大于 $Bm^2$ 的不同枢轴。其中 $B$ 为正整数，$A$ 为固定实数。这里仍需排除足够多的高次枢轴，才能在无上限模型中得到 [SECOND-TERM](../../MultiplicationBudget/general-degree/SECOND-TERM.md) 式 (1) 的反向界。未将上限模型的证明用于无上限模型的充分结论。

## 从实际实程序到枢轴记录

1. [Point](Point.lean)、[Packets](Packets.lean)、[Apply](Apply.lean) 与 [Independent](Independent.lean) 对应 [ROBUST-GROWTH §1](../../MultiplicationBudget/general-degree/ROBUST-GROWTH.md#L32-L80)。取实系数输出族上的所有实值函数组成的环。无非零有理关系等价于坐标函数代数独立。选取避开非零多项式取值的素理想，再取商的分式域，得到单个特征零域点。对每个输出选实际程序并补足门数，按系数映入该域，逐门保持可用空间、乘积和次数上界。最高系数仍非零。任意中间升次和抵消的原始程序只使用自动界 $2^m$，`attainable_auto` 是与原模型的集合相等。
2. [History](History.lean)、[Pivots](Pivots.lean) 与 [Ledger](Ledger.lean) 删除落入先前空间的乘积。保留 $n\le m$ 门。每步取新乘积减去旧向量的最小可能次数 $z$，这个次数一定是新枢轴。旧集合 $D$ 从 $\{0,1\}$ 开始，连续插入不同的 $z$，允许 $z$ 比前面的枢轴小。实际门的两因子中较大次数为 $a$，有 $z\le 2a$。
3. [Parameters](Parameters.lean)、[Over](Over.lean)、[Stable](Stable.lean) 和 [Loss](Loss.lean) 对应 [ENERGY §1](../../MultiplicationBudget/general-degree/ENERGY.md#L24-L53)。若旧空间定义在已记录的系数域上，用 $D$ 中不超过 $a$ 的行记录较大因子，再只记录较小因子中满足 $a+j\le z$ 或 $a+j\in D$ 的行。证明对在记录域上为线性且消去 1 的任意泛函逐系数作用。若较小因子的像非零，其最高次 $j$ 是旧枢轴，乘较大因子后的次数 $a+j$ 又必须不超过 $z$ 或由旧空间抵消。因此该行已记录，矛盾。由对偶分离恢复全部系数。记
   $$
   c(D,a,z)=2\#\{j\in D:j>a\}+\#\{j\in D:j\le a,\ a+j>z,\ a+j\notin D\}.
   $$
   本包使用的是强制省下的坐标数。最后读出再记至多 $n+2$ 项，利用代数独立拟阵的秩得 $r+\sum c_i\le n^2+4n+1$。未把各门的此项下界等同于实际相对超越次数损失。

## 能量和截断

[Charge](Charge.lean)、[Pair](Pair.lean) 和 [Axis](Axis.lean) 对应 [ENERGY §§1–2](../../MultiplicationBudget/general-degree/ENERGY.md#L24-L109)。把新枢轴放在 $y=\log_2 z$，当 $z>a$ 时取 $x=\log_2(z/a)$。密度为区间 $(y+x-2,y]$ 与 $(y-x,y]$ 的示性函数之和的一半。其质量为一。两条可能少收费的旧行 $j,a+j$ 作为一对，证明它们与新密度的重叠积分之和至多一。单行、双行和配对合计后，新添的平方积分至多为该门收费加一。

[Energy](Energy.lean) 和 [Threshold](Threshold.lean) 对应 [ENERGY §§3–4](../../MultiplicationBudget/general-degree/ENERGY.md#L110-L164)。记 $N(M)$ 为最终空间中 $1<z\le M$ 的枢轴数。对 $1\le d\le M$，同一记录给所有截点的约束

$$
 \frac{(N(M)-d)_+^2}{\log_2(M/d)+2}\le\sum c_i+n.
$$

这里右边计入全部门，未将其标为原稿式 (1) 对每个任意子族的逐门费用版本。[Filled](Filled.lean)、[Truncate](Truncate.lean)、[TruncatedEnergy](TruncatedEnergy.lean) 还允许 $z\le a$ 时取 $x=0$，此时整条密度的高度至多一半。对 $2\le d\le M$，$2d\le z<4d$ 的枢轴至少保留一半质量，$4d\le z\le M$ 的枢轴保留全部质量。互异整数枢轴在截断后总共至多漏去 $3d$ 个单位。对任意 $u\ge0$ 积分平方不等式得到

$$
 2u(N(M)-3d)\le\sum c_i+n+u^2\log_2(M/d).
$$

[Quarter](Quarter.lean) 代入 $d=\lceil K/4\rceil$，$u=K$，$M=Bm^2$，得

$$
 r\le m^2-L+(7/2+\log_2 B)K^2+9m+2K(n-N(M)).
$$

[Reciprocal](Reciprocal.lean) 给出从这个次数界转到分母余项的余量控制。受限模型中最后一项消失。无上限情况下它仍保留。

## 复现

采用 [公共校验器](../verify_package.py) 与 [本包入口](check.py)。在仓库根目录中，令 `CORE` 指向经 `Legacy4371/verify.py` 重建核验的核心目录，执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/ReverseBounds/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

空目录重建按实际导入闭包先核验 11 个 Connections、24 个 BudgetAsymptotics、43 个 TaperedConstruction，再核验本包 32 个模块。110 项全部通过 `--trust=0`、警告视为错误及禁用两种自动隐式参数，并逐模块 `leanchecker -v` 核对名称。本包 [Audit](Audit.lean) 对 390 条局部声明逐一执行 `collectAxioms` 和 `#print axioms`，包括 304 条定理常量，其中 183 条为源码具名证明。356 条使用三项标准公理，27 条仅依赖 `propext`，7 条仅依赖 `propext` 与 `Quot.sound`。冻结声明、直接项目依赖和声明行号见 [DECLARATIONS.tsv](DECLARATIONS.tsv)。这是作者复验，独立数学复审和独立盲审另计。

|对象|SHA-256|
|---|---|
|32 个 Lean 源和 check.py 的文件名到摘要映射| `1fbd1ebe6c90d3904ac5a3bebaf7bb373e190e196ab07e6542a8f2f3025d7f12` |
|78 个上游模块名到摘要映射| `0e745a3a4215e2e4621c460b8703020faa81b1a017368c9c0b7ce98bb2aa3724` |
|check.py| `9a3b84d5f4305bf6c9a1a7219eaa2c71c2ec486fca8de2c59548880306cc5c18` |
|[AUDIT.json](AUDIT.json)| `f8fd7f8f7b61320d5f5e50deb73b9be85cf80b6adf4ae4d828e8cc08dd228d73` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `371346219bcf9357da904ecce61dfaa010be2bc35414dc48af911ec630b1f1e6` |
|可通过 --report 生成的逐常量记录| `6075595a3d71831a822abfbb5aaeb3e76d0bb121519407f6d60213faa05b5a6e` |

映射按键排序，用无空格紧凑 JSON 取摘要。编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
