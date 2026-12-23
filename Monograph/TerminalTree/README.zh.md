# 第五章 · 单一来源的终端抽样

命名空间为 `MultiplicationBudget.TerminalTree`。对应研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [SECOND-TERM](../../MultiplicationBudget/general-degree/SECOND-TERM.md) 第 4 节与 [PROB-PACK](../../MultiplicationBudget/general-degree/PROB-PACK.md) 第 1 至 3 节。两份原文 SHA-256 分别为 `6773bcf8b9aa11b0f1253c1bab3fbb1e498c7ebbd0c055436cc5c97a586840ea`、`1d7d10c4a60422fd9f09352e660a5304034136df9673c25d467fdb809177131b`。依赖 [Pools](../Pools/README.zh.md) 和 [TerminalTests](../TerminalTests/README.zh.md)。

## 首层的三个排除事件

取一个有限均匀样本上的非负整数随机变量 $x$，其值域已在某个可达前缀中。若 $f$ 为门费用上界，要求任意至多 $f$ 个值的集合质量至多 $1/8$。首层有 $M$ 个位置，要求独立两次取值之和的最大原子 $p$ 满足 $Mp\le1/4$。

[Source](Source.lean) 先固定第一个值，再对依赖它的第二个允许集合求平均。两次费用排除各至多 $1/8$，已用和的排除至多 $1/4$。[Admission](Admission.lean) 因此给出比例至少 $1/2$ 的允许对。[Advance](Advance.lean) 与 [First](First.lean) 在同一条可达分支内逐门加入，得到首层的柱事件比较和始终互异的池值。

## 递减宽度

[Width](Width.lean) 将顶端池宽定为 $m$，每向下一级将宽度乘以 $16$。相对于文稿的等宽中间层，这种取法在固定深度下增加常数，用上一级的互异性即可控制重复和。若 $f\le m$，每个上层的允许比例仍至少 $1/2$，包括要求两个父下标互异且不再使用的顶端两层。

共有 $d+3$ 层，首层宽 $M=16^{d+2}m$，门总数至多 $2M$。普通层比较常数递推为 $C_0=2$、$C_{j+1}=8C_j^2$。若比较覆盖 $u$ 个参考位置，且 $w^2(2^{d+1}u)\le16^2m$，则各层碰撞矩估计中的 `overhead` 均至多 $2$。[Build](Build.lean) 与 [Finish](Finish.lean) 将每个四分支的参考值精确识别成 $2^{d+1}$ 次独立样本之和，最终比较常数为 $8C_d^4$。文稿的 $H=2^{16}$ 对应 $d=15$。

[Main](Main.lean) 的 `obstruction` 允许输入任一已达前缀和任一后续可用位置集合，明确量化首层及 $H$ 次卷积原子界、比较参数与余下费用。`rebase` 仅在给定位置改用该可达状态作为起点，保留既有的分支规则与所有截面约束。所得单一试验与 [TerminalTests](../TerminalTests/README.zh.md) 的高枢轴抽取合用，当 $17e<a^2$ 时矛盾。
## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/TerminalTree/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、20 个 CutRanks、34 个 Packing、32 个 Pools、29 个 ReverseBounds、22 个 Specialization、43 个 TaperedConstruction、9 个 TerminalTests、31 个 Variations、13 个 WitnessCodes、6 个 WitnessRows、8 个 WitnessSampling，再通过[公共校验器](../verify_package.py) 检查本包。上游 282 个模块及本包 9 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。本次作者复验从空目录编译全部模块。本包 9 个模块和上游 0 个模块当次逐一重放，上游其余 282 个模块对照此前已逐一重放的空目录构建（Packing 的 214 个、Pools 的 32 个、TerminalTests 的 9 个、WitnessCodes 的 13 个、WitnessRows 的 6 个、WitnessSampling 的 8 个）。逐项核对工具链、源码、重放记录及新旧 .olean、.olean.private、.olean.server、.ir、.ir.sig 的字节摘要。上游模块名到各后缀文件摘要的映射 SHA-256 为 `8428a5b423c07e6395eca24faab4a95546beb040221237a334da79b47f81f20b`。上列公开命令会重新执行全部重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 79 条局部声明，含 58 条定理常量及 19 条源码具名证明。56 条依赖 `Classical.choice`、`Quot.sound`、`propext`，19 条不依赖公理，4 条依赖 `propext`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|9 个 Lean 源与 check.py 的文件名到摘要映射| `fa2557258fe7f3d95ef326507cd0c1f128d6d7777b2a12abe7a5c26152e801e4` |
|282 个上游模块名到摘要映射| `93a4d84a99823b72392cb466fda38eaf7cc03384290cf41cf3d9fc40047cffd3` |
|check.py| `396f869b1a62478a4a063cfa077a2a177de12fc3c4625e39a231155dd902e79d` |
|[AUDIT.json](AUDIT.json)| `dd56211e30fe938ea480548d1a85baff31d4b49364a97c3b691f7501126a5420` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `84e2fef8beade3fd91e61dccd8e89c46ef8c629923bb0b143ee8befa73441081` |
|可用 --report 复算的逐项记录| `b81ed9e338a155dd45f084f37cd10efe383a3760af8219b606ed6cacd1322aa7` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
