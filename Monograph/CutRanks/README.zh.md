# 第五章 · 无中间次数约束的切口秩与超线性缺口

[Main](Main.lean) 与 [Asymptotic](Asymptotic.lean) 的命名空间是 `MultiplicationBudget.CutRanks`。若 $c<\sqrt{8/27}$，对所有充分大的 $m$ 及所有整数 $r\ge m^2-cm\sqrt m$，存在非零有理多项式在至多 $m$ 次乘法所得的全部实系数恰 $r$ 次输出上恒为零。于是

$$
 \liminf_{m\to\infty}\frac{m^2-d(m)}{m\sqrt m}
 \ \ge\
 \liminf_{m\to\infty}\frac{m^2-D(m)}{m\sqrt m}
 \ \ge\sqrt{8/27}.
$$

`real_liminf`、`algebraic_liminf` 将两种缺口分别与常数比较。$d\le D$ 来自 [ReverseBounds](../ReverseBounds/README.zh.md)。极限取扩展实数，允许比值趋于无穷。`pivot_gaps_liminf` 和 `multicut_liminf` 专门给出 $1/\sqrt{12}$ 和 $\sqrt2/3$ 两个原结论。

研究基线为 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。独立点与记录基沿用原稿所引 A. Khan 的思路。本包给出一条组合证明，将同一切口的两笔费用相消，利用前缀能量与移位独立性取得更大的常数。它覆盖前两篇的主结论以及第三篇的切口秩界，不声称逐项复现前两篇中归一化雅可比或多切口加权森林的论证。

|研究稿|SHA-256|
|---|---|
|[PIVOT-GAPS](../../MultiplicationBudget/general-degree/PIVOT-GAPS.md)|`ea7b68ea6124ce107b138e29e35894c5419b7d8885719664db6f0f2ef5db365d`|
|[MULTICUT](../../MultiplicationBudget/general-degree/MULTICUT.md)|`1c4eeb258f03680a0f611a01725c215cb7d05c4377a9e6bb6f176206496f0484`|
|[ROBUST-GROWTH](../../MultiplicationBudget/general-degree/ROBUST-GROWTH.md) §2|`825627097a82d295806f0c0e467e6acf5d5c18a1c1355e2f35b5ccfd3a3a36b6`|
|[ENERGY](../../MultiplicationBudget/general-degree/ENERGY.md)|`f63cc19a52fc9f9d86d8752b6b25c514865500435ac783b62cc0ee09f4589177`|

## 反向传递

[Derive](Derive.lean) 先在代数独立元生成的子代数上给定一个到对偶数的同态，零阶为恒等，一阶取任意指定值。通过局部化和特征零域扩张的形式光滑性将它提升到整个域。取其一阶分量得到 $\mathbb Q$ 导子。[Tangent](Tangent.lean) 逐系数作用，证明和、乘积和数乘公式。若输出的 $r+1$ 个系数代数独立，所能得到的变分覆盖 $P_r=K[X]_{\le r}$。

取有效门数 $n=k+\ell$，$V$ 为完成前 $k$ 门后的空间。[Reverse](Reverse.lean) 从输出向前传过 $\ell$ 门，维护 $2\ell+1$ 对 $(R_j,v_j)$。响应为 $\sum R_j\,\partial v_j$。穿过乘积 $FG$ 时，把 $v_j$ 写成 $w_j+c_j FG$。保留各 $w_j$，将 $\sum c_jR_j$ 分别乘上 $G,F$ 传给 $F,G$，剩余项属于 $FG$ 乘旧乘子的张成空间。因而误差秩至多为奇数之和 $\ell^2$。

[Restrict](Restrict.lean) 先限制导子消去记录前缀空间所用的有限个数，再计入解除限制的秩开销。设记录账本中已节省 $c$，令 $U$ 是切口处乘子的张成空间。[Cut](Cut.lean) 的 `history_cut` 证明存在 $E$ 使得

$$
 P_r\subseteq VU+E,\qquad \dim V=k+2,\qquad \dim U\le 2\ell+1,\qquad
 \dim E+c\le k^2+3k+\ell^2.
$$

设 $H(n)=n^2+4n+1$。[Ranks](Ranks.lean) 和 [High](High.lean) 证明 $V,U$ 两组枢轴次数的和集中严格超过 $r$ 的不同次数至多有 $H(n)-r-c$ 个。[Symmetric](Symmetric.lean) 与 [Shifts](Shifts.lean) 控制可移位的独立族。若 $V$ 中的 $s$ 个元素以 $P_r$ 中的多项式为系数时仍线性独立，则

$$
 (2\ell+1)s+2(r+c)\le 2H(n)+(2\ell+1).
$$

## 覆盖与常数

[Separated](Separated.lean) 在 $V$ 的枢轴中取极大子集 $A$，使不同次数之差严格大于 $r$。取相应的多项式，最高次数不会相撞，故可在上式取 $s=|A|$。每个枢轴离某个 $y\in A$ 至多 $r$。[Mass](Mass.lean) 和 [Windows](Windows.lean) 使用前缀的对数密度，质量至少 $k-2$，平方积分至多 $c+k$。令 $\epsilon=\log_2((m+1)/m)$。对不超过 $16m^3$ 的低端使用整个对数区间，其上只需对每个正 $y\in A$ 覆盖 $(\log_2 y-2-\epsilon,\log_2 y+\epsilon]$。各窗口可以重叠。故 [BoundedWidth](BoundedWidth.lean) 对每个 $u\ge0$ 给出

$$
 2u(k-2)\le c+k+u^2\big[\log_2(16m^3)+(2+2\epsilon)|A|\big].
$$

若 $2u^2(2+2\epsilon)\le 2\ell+1$，与切口独立性界合用就能消去 $c$ 和 $|A|$。[OneCut](OneCut.lean) 取 $\ell=\lceil m/3\rceil$，也处理有效门数不足 $\ell$ 的情形。对 $m>0$、$0\le 2u\le m$、$2u^2(2+2\epsilon)\le 2m/3$，有

$$
 2u(2m/3-3)+r\le H(m)+m+\tfrac12+u^2\log_2(16m^3).
$$

[Negligible](Negligible.lean) 和 [Main](Main.lean) 取 $u=\alpha\sqrt m$，$0<6\alpha^2<1$，余项除以 $m\sqrt m$ 后趋零。令 $4\alpha/3$ 逼近 $\sqrt{8/27}$ 即得所需的同次反向障碍。全程允许中间项超过目标次数，允许随后抵消。

## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/CutRanks/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、29 个 ReverseBounds、43 个 TaperedConstruction，再通过[公共校验器](../verify_package.py) 检查本包。上游 107 个模块及本包 21 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 213 条局部声明，含 168 条定理常量及 91 条源码具名证明。204 条依赖 `Classical.choice`、`Quot.sound`、`propext`，6 条依赖 `propext`，2 条依赖 `Quot.sound`、`propext`，1 条不依赖公理。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|21 个 Lean 源与 check.py 的文件名到摘要映射| `9bfb788a7fe3e2902a2ec8d04875099ccf213c26c64fa5cc8c1e75e78b85bce2` |
|107 个上游模块名到摘要映射| `fc1ccc54b6c8245aa36c8d9aad2f3c4cb0f274f85a446c8e458ff9a01278ff8b` |
|check.py| `569c8763a1fcfbd4484bec11616b7c557435dd7a76edc1fc3d47bee58dcbc28c` |
|[AUDIT.json](AUDIT.json)| `452dd21717ea1a9c8e3b3517fb08852871c492b4f49db127b635d9d814a1cc0e` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `4ba6c19b76806c47a9aa7384f05f3dd05d4219684ceab462e7ed111103ff3db1` |
|可用 --report 复算的逐项记录| `efe5aaee835f2032642864b7b0d17bdd8a658ad6ed28b165a5c92da458354645` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
