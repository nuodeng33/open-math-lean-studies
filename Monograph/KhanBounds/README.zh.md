# 第五章 · 十四门起的无中间次数约束上界

本包证明研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [KHAN-SIEVE](../../MultiplicationBudget/general-degree/KHAN-SIEVE.md) §§1–2 手工范围的结论。原稿 SHA-256 为 `f0139bb17fb60f9062f238195cbec0d2eea7ec5228e6782f44d63064677a8bf6`。独立输出、记录基、规范化、增长费与末门取余来自该稿所引 Khan 的方法。这里保留原稿的改进，利用缺位与两向强制计数、低枢轴增长及两个互补的末门计数。

[Large](Large.lean) 与 [Distance](Distance.lean) 的命名空间是 `MultiplicationBudget.KhanBounds`。对所有 $m\ge14$，$r\ge m(m-1)$，有非零有理多项式在所有至多 $m$ 次乘法、恰好 $r$ 次的实际实输出以及同次欧氏闭包上恒为零。于是 $d(m)\le D(m)<m(m-1)$。输出闭包内部为空，存在严格正距离的同次目标，任意系数代数独立的实目标也都满足严格分离。没有给中间乘积添加目标次数限制。前缀记录允许降次与抵消。

这里覆盖的是十四门起的证明。原稿 §§3–4 对十至十三门另用连续两门的特殊节省和整数筛，这些不由本包的前三门检查推出。本包未宣称确定任何新预算的精确最大次数。

## 逐门记账

[Normalize](Normalize.lean) 先将两个正次数输入各自改成首一，减去常数。新旧乘积相差一个非零因子及旧向量，故扩充后的寄存器空间相同。记 $D$ 为此门前所有枢轴，含 0，已有 $k$ 门，$|D|=k+2$。两个因子次数记为 $a\ge b>0$。新枢轴为 $z$，若 $z<a+b$，则 $a+b$ 必须属于 $D$。

[Rows](Rows.lean)、[Payment](Payment.lean) 与 [Fees](Fees.lean) 中 $i,j$ 为严格超过 $a,b$ 的旧枢轴数。先记录首一因子 $F$，再记录 $G$ 的正低枢轴行，省去 $a+d>z$ 且 $a+d\notin D$ 的 $d<b$ 行。无论已知因子为哪一个，若有线性泛函在新记录域上消去 1 且逐系数作用不消去另一因子，其像的最高次必是旧枢轴。把乘积的旧空间校正一并代入，迫使这一行在已付费列表内，矛盾。这样两种方向分别成立，可以选省得较多者。

[Reduce](Reduce.lean) 把所有旧枢轴行逐一消掉，再把新行首一化。[Gap](Gap.lean) 只需记录低于 $z$ 且不在旧集合中的行。在 $z=a+b$、两因子前一次数行均不是旧枢轴且所有旧次数均小于 $z-1$ 时，还可省去 $z-1$ 行。首一因子在前一次数的系数都可从旧记录域恢复，乘积相应系数是两者之和。这覆盖了前三门到 8 次时的额外节省。

[Track](Track.lean) 记总节省 $e$，每步把两向强制计数的节省与缺位计数的节省取最大。实现递归保持实际寄存器空间定义在至多 $k(k-1)-e$ 个数生成的域上。对代数独立的最终系数，任何读出至多再用 $k+2$ 项，所以 $r\le k^2+1$。当 $m=n+1$ 且 $r\ge n^2+n$ 时，少一门已经不够，末门不能冗余。

## 末门和增长

[Terminal](Terminal.lean)、[Endgame](Endgame.lean) 和 [Necessary](Necessary.lean) 对同一有序次数对同时保留末门测试。固定首一因子 $F$ 后，把旧空间读出在次数 $a$ 的系数移到另一个因子的常数中。于是读出只记 $|D|-1$ 个数。再记另一个因子所有 $a+d\le r$ 的枢轴行。若 $a>r$，则后一列表为空，而读出的抵消又要求有旧枢轴 $a+b>a$，总参数已少于 $r+1$。否则设 $h_D(t)=\#\{j\in D:j>t\}$，得到

$$
 r+e+h_D(a)+h_D(r-a)\le n^2+2n+2.
$$

记 $x$ 为不超过 $r$ 的最大枢轴，取另一个 $y<x$ 满足 $x\le2y$。[Growth](Growth.lean)、[Advance](Advance.lean) 和 [Seeds](Seeds.lean) 证明对 $k\ge3$、$r\ge8$ 而言，若非负整数 $u$ 满足 $u+e+2h_D(r)\le 2k+2$，则 $\tau(u)\le2x$，其中 $\tau(0)=2,\ \tau(1)=3,\ \tau(u+2)=2\tau(u)$。前三门从 $\{0,1\}$ 出发，由 Lean 内核穷尽所有首次数和低次抵消选择。其后只有节省小于二且新增低枢轴时需要扩大 $x$。此时全局最大次数必在乘积中，节省零时至少翻倍，节省一时至少变成 $3/2$ 倍。

[Barriers](Barriers.lean) 令 $u=2n+2-e-2h_D(r)$。若 $r\ge n^2+n$，则 $u\ge n$。当 $2x>r$，末门上式左端的两项秩之和至少为 $2h_D(r)+1$，当 $x+y>r$ 时至少为 $2h_D(r)+2$。对所有 $n\ge13$，$u=n$ 和 $u=n+1$ 时增长恰分别强制这两个更严格的界，$u\ge n+2$ 时则直接有 $x>n^2+u\ge r$。三个情形全部排除。

## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/KhanBounds/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、29 个 ReverseBounds、43 个 TaperedConstruction，再通过[公共校验器](../verify_package.py) 检查本包。上游 107 个模块及本包 17 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 288 条局部声明，含 223 条定理常量及 64 条源码具名证明。250 条依赖 `Classical.choice`、`Quot.sound`、`propext`，19 条依赖 `Quot.sound`、`propext`，17 条不依赖公理，2 条依赖 `propext`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|17 个 Lean 源与 check.py 的文件名到摘要映射| `90a989bd62fc95e4fb1cd09281985165e05552e3e68223041795458a4e2f472f` |
|107 个上游模块名到摘要映射| `fc1ccc54b6c8245aa36c8d9aad2f3c4cb0f274f85a446c8e458ff9a01278ff8b` |
|check.py| `569c8763a1fcfbd4484bec11616b7c557435dd7a76edc1fc3d47bee58dcbc28c` |
|[AUDIT.json](AUDIT.json)| `65e9744ca5a5ca7534aeb95302690072ac26c64341a99dd8ea20ff779abced58` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `db0be15b180431fb05f0057d6cfae90b39c884430be7e1f623a2c4e406eee8fa` |
|可用 --report 复算的逐项记录| `178f62bc4f90047150294ba816209cd0b7269b21cfbacdd207927c0a3e46af9a` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
