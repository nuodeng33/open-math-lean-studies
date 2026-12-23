# 第五章 · 终端联合试验与截面费用

命名空间为 `MultiplicationBudget.TerminalTests`。对应研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [SECOND-TERM](../../MultiplicationBudget/general-degree/SECOND-TERM.md) 第 4 节末段及 [SUMSET-WITNESSES](../../MultiplicationBudget/general-degree/SUMSET-WITNESSES.md) 第 1 节。两份原文的 SHA-256 分别为 `6773bcf8b9aa11b0f1253c1bab3fbb1e498c7ebbd0c055436cc5c97a586840ea`、`c21c68c387724652669cb3252b5b2510b77cd66be12dd7256e08777d308b0c1f`。上游为 [Pools](../Pools/README.zh.md) 与 [WitnessCodes](../WitnessCodes/README.zh.md)。

## 联合概率

给定 [Pools.Compared](../Pools/Final.lean) 的参考随机变量 $Y$ 和同一个实际终端样本 $X$，每个终端由四个参考位置相加。参考分布任一原子至多 $\rho$。比较代价为每个终端 $c$，每个受影响的参考位置 $w\ge1$。若 $1\le\rho w^8$，则 [Transfer](Transfer.lean) 的 `patterns` 对任意 $r$ 个不交有向对、其中任意 $r_0$ 个已知差、其余任意指定的带符号和以及任意附加成功事件给出
$$
 \Pr(\text{成功且全部等式成立})\le\rho^{r-r_0}c^{2r}.
$$
比较试验须覆盖 $8r$ 个参考位置。[Uniform](Uniform.lean) 将有限均匀平均直接写成概率测度。该界不要求实际样本在成功后保持独立。

[Clause](Clause.lean) 证明，改变某个未暴露对的一个参考位置不会改变任何已知差或其他等式。[Open](Open.lean) 逐一核对八个符号位置，只要其中一个位置未受影响，固定其余项后该等式便指定这个参考值。因此每失去一项 $\rho$ 的收益，至少已标记八个位置。[Test](Test.lean) 借用上游的逐坐标平均，得到比较所需的全体遮挡集合估计。

## 同一个样本与任意后选的乘子集

设实际终端共有 $m\le n$ 个，$h\ge3$，$r=h^2$。记目标次数为 $d$，令
$$
 P=4^r n^{2r}\rho^{r-h}c^{2r}.
$$
[Budget](Budget.lean) 验证有 $r$ 个不交等差对的概率和见证编码失效的概率均至多 $P$。[Ready](Ready.lean) 另要求 $(d+1)\rho\le b$、$1\le b w^4$、$2cb+2P<1$。于是对每个 $2a\le m$，存在一个样本，至少 $a$ 个终端高于 $d$，且同时避开这两种失效。

[Main](Main.lean) 的 `Ready.extract` 取 $2048h^4(3h^2)\le a\le m/2$，从同一可达状态抽取 $a$ 个高枢轴组成 $A$，所有非零差的重数至多 $3h^2$。对任意之后选取的非负整数集 $D$，只要 $|D|\ge a$，就有 $a^2\le17|A+D|$。[Natural](Natural.lean) 对集合和与差分别核对自然数及整数版本。`Ready.necessary` 代入实际分支的截面费用约束，若剩余费用至多 $e$ 且 $(k+2)a+e\le(k+2)(2l+1)$，则
$$
 a^2\le17e.
$$
此处 $k$ 为截面位置，$l$ 为余下门数。比较试验、原子界和可用预算仍是入口的显式条件。
## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/TerminalTests/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、20 个 CutRanks、34 个 Packing、32 个 Pools、29 个 ReverseBounds、22 个 Specialization、43 个 TaperedConstruction、31 个 Variations、13 个 WitnessCodes、6 个 WitnessRows、8 个 WitnessSampling，再通过[公共校验器](../verify_package.py) 检查本包。上游 273 个模块及本包 10 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。本次作者复验从空目录编译全部模块。本包 10 个模块和上游 0 个模块当次逐一重放，上游其余 273 个模块对照此前已逐一重放的空目录构建（Packing 的 214 个、Pools 的 32 个、WitnessCodes 的 13 个、WitnessRows 的 6 个、WitnessSampling 的 8 个）。逐项核对工具链、源码、重放记录及新旧 .olean、.olean.private、.olean.server、.ir、.ir.sig 的字节摘要。上游模块名到各后缀文件摘要的映射 SHA-256 为 `cfdefc20f9da90ef2b0a0c090b42e0d1f10bbed179abfce913f1b9fd6f0efb48`。上列公开命令会重新执行全部重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 70 条局部声明，含 50 条定理常量及 21 条源码具名证明。58 条依赖 `Classical.choice`、`Quot.sound`、`propext`，7 条不依赖公理，4 条依赖 `propext`，1 条依赖 `Quot.sound`、`propext`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|10 个 Lean 源与 check.py 的文件名到摘要映射| `ad4073b7730166194082a1abc9731e35a66c132b7d20f0a601f59410fca6518f` |
|273 个上游模块名到摘要映射| `b5821f098684720aca5427f5ca09d8d5a119b60228b6b303e2f41ba811f8c533` |
|check.py| `1f4c421a7ca4074e95cfd4e928b8952787cfac4980efc97110544bb4d2b5b60a` |
|[AUDIT.json](AUDIT.json)| `6a79dc7fe165ff9aaba38f9b04d822b773cec96590ce39d9f53b082cd08f3046` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `bab908e2ed83f0acd8adf5d2e2bc9e8c3b9f44df92499e69cee477bc6656dbf2` |
|可用 --report 复算的逐项记录| `00b9467c2f2ed99ca66bbbb94d2e5d3e991f785e379e6bd3423351141696d67a` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
