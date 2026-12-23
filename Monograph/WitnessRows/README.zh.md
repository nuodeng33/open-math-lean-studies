# 第五章 · 和与交叉差的双重计数

命名空间为 `MultiplicationBudget.WitnessRows`。对应研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [SUMSET-WITNESSES](../../MultiplicationBudget/general-degree/SUMSET-WITNESSES.md) 第 2 节，原文 SHA-256 为 `c21c68c387724652669cb3252b5b2510b77cd66be12dd7256e08777d308b0c1f`。自然数枢轴接口接 [Packing](../Packing/README.zh.md)。

## 见证

取任意有限整数集 $A,D$，均有 $N$ 项。设 $A$ 中每个非零差的有序表示数至多 $M$，取整数阈值 $R$ 满足 $2NM\le R^2$。若 $17|A+D|<N^2$，则 [Main](Main.lean) 的 `extraction` 给出超过 $12N^2$ 个有向见证
$$
 (a,b,d,e)\in A^2\times D^2,\qquad a+d=b+e,\qquad a\ne b.
$$
每个见证的和 $a+d$ 在 $A+D$ 中、交叉差 $a-e$ 在 $A-D$ 中，各自至多有 $R$ 个表示。这里的 $D$ 可含任意负数。`natural` 将无截断的整数差重数与自然数枢轴使用的交叉加法条件接通。

## 为什么两种行都要保留

[Rows](Rows.lean) 令 $D_x=\{d\in D:x-d\in A\}$。当 $x\ne y$，映射 $d\mapsto(x-d,y-d)$ 将 $D_x\cap D_y$ 单射到非零差 $x-y$ 的表示集合。若 $C$ 为表示数超过 $R$ 的和的集合，$L=\sum_{x\in C}|D_x|$，则 [Heavy](Heavy.lean) 以 Cauchy 不等式给出
$$
 L^2\le N(L+M|C|^2),\qquad R|C|\le L,\qquad L\le 2N.
$$
故重行的平方和至多 $2N^2$。把 $D$ 换成 $-D$ 即得到交叉差的同一估计。[Quads](Quads.lean) 按这两个中心分别计数，每个中心下的见证均由其两端的 $D$ 值确定。[Light](Light.lean) 从加法能量中删去两类重行和对角线，每类重行至多损失 $2N^2$，对角线至多损失 $N^2$，剩下的见证保留两个方向。

[Adjacent](Adjacent.lean) 固定一个 $A$ 端点和一个 $D$ 值。若二者在同一边，另一个 $D$ 值受和行约束。若二者交叉，另一个 $D$ 值受差行约束。合并两类各至多 $R$ 个可能，再允许任取一对旧 $A$ 端点之一，所得排除集合至多有 $4R$ 项。此估计供后续抽样在任意一个坐标上使用。
## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/WitnessRows/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、20 个 CutRanks、1 个 Packing、29 个 ReverseBounds、22 个 Specialization、43 个 TaperedConstruction、31 个 Variations，再通过[公共校验器](../verify_package.py) 检查本包。上游 181 个模块及本包 7 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。本次作者复验从空目录编译全部模块。本包 7 个模块和上游 0 个模块当次逐一重放，上游其余 181 个模块对照此前已逐一重放的空目录构建（Packing 的 181 个）。逐项核对工具链、源码、重放记录及新旧 .olean、.olean.private、.olean.server、.ir、.ir.sig 的字节摘要。上游模块名到各后缀文件摘要的映射 SHA-256 为 `bcf75527418d32104830ae14ffd12eefe530e129128aca6d70f542b62fcd6921`。上列公开命令会重新执行全部重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 91 条局部声明，含 77 条定理常量及 27 条源码具名证明。82 条依赖 `Classical.choice`、`Quot.sound`、`propext`，7 条不依赖公理，1 条依赖 `Quot.sound`、`propext`，1 条依赖 `propext`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|7 个 Lean 源与 check.py 的文件名到摘要映射| `4d17f51f51322b236aaf0dacc09b9137d2a5d102638ccca0d29c39b54934aa8e` |
|181 个上游模块名到摘要映射| `eac904ee1b2308b87f6d11d5b0ac4023ddcf0eecf0cb307576ab71bbf741d793` |
|check.py| `fe04e5f38064b2245fe11a510a3332635999746a233c094fd1fdc9f11978aa93` |
|[AUDIT.json](AUDIT.json)| `099d3b32450d5225c70d16e67e3c7a5af98a4bf3d0cd620ac4a60962975e758b` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `f24104067c742f267705d67ed2040c67c9cb3d2a1159bb4658f899ede1ba3290` |
|可用 --report 复算的逐项记录| `4429f6bd612383530f7b34207cb6132e4581ba62b0cdc313f760ec27f161a20b` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
