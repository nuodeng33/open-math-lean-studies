# 第五章 · 自适应移位宽度与二分之一常数

命名空间为 `MultiplicationBudget.ShiftProfiles`。原稿取研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [ADAPTIVE-HALF](../../MultiplicationBudget/general-degree/ADAPTIVE-HALF.md)，SHA-256 `3027b741becc26d5c0aeb2a1d6badf561ad6c569d3aa96f8f72519be9b2f6351`。计费和切口沿用 [Variations](../Variations/README.zh.md)。系数独立点取自 [ReverseBounds](../ReverseBounds/README.zh.md)，前向构造取自 [TaperedConstruction](../TaperedConstruction/README.zh.md)。

## 结果

记 $T=\log_2m$。对每个 $c<1/2$，所有充分大的 $m$ 及所有 $r\ge m^2-cm^2/T$，[Obstruction](Obstruction.lean) 的 `obstruction` 给出一个 $r+1$ 元的非零有理多项式，在全部至多用 $m$ 次乘法、输出次数恰为 $r$ 的实程序输出系数上恒为零。中间次数不受目标次数约束。对应的 `independent_upper` 对独立点的辅助次数界 $b$ 一致成立。

[Main](Main.lean) 的 `bounds`、`adaptive_half` 和 `algebraic_half` 分别处理任意 $d(m)\le a(m)\le D(m)$、实边界和代数边界，得到
$$
 \frac12\le\liminf\frac{(m^2-a(m))T}{m^2}
 \le\limsup\frac{(m^2-a(m))T}{m^2}\le1 .
$$
本包只证明上述界。首项常数等于一和精确第二项需另证。

## 宽度与局部递推

设 $P_r$ 为次数至多 $r$ 的多项式空间。[Score](Score.lean) 取未归一化差值 $S_r(W)=\dim(WP_r)-(r+1)$。逐次多乘一个 $X$ 的秩增量不增，因而 $h\le r$ 时有 $S_{r-h}(V)\ge(1-h/(r+1))S_r(V)$。[Transfer](Transfer.lean) 在 $U\subseteq W\cap P_a$、$g\ne0$、$\deg g\ge a$、$gV\subseteq WP_h+P_h$ 下证明
$$
 S_r(W)\ge S_r(U)+\left(1-\frac h{r+1}\right)S_r(V)-h .
$$
证明比较 $gVP_{r-h}$ 和 $P_{a+r}$ 的交，交维数至多 $r+1$。

对 $W\subseteq V_t$，[Rows](Rows.lean) 沿 $1,X$ 和各乘积的前缀取阶梯基。若 $S_r(W)<v\le D_0(h+1)$，则按时间抽取的 $h$ 移位独立行至多 $D_0$ 个。固定这些行及待测行所用的标量，按实际导子空间的余维计费。在 $D_0(m+2+B)\le B^2$ 下，[Exceptional](Exceptional.lean) 使例外行数至多 $B$。[Branch](Branch.lean) 从多于 $\operatorname{codim}W+B$ 个候选门中选最后一个合格行。若 $b$ 是该门之前的候选数，$c_i$ 为该门原费用，则两个前驱子空间在 $V_i$ 中的余维各至多 $b+c_i+B$，总和至多 $2b+c_i+B$。[Response](Response.lean) 对落选关系微分，得到上式所需乘法包含。

## 层号分配与终点

跳过前 $a$ 个门，之后用从零开始的层号。设 $L_j$ 为第 $j$ 层已有门数，$Q_i(y)$ 为门 $i$ 之前所有层号至少 $y$ 的门数。[Assign](Assign.lean) 把门 $i$ 放到满足 $2\ell L_j\le2d_0+c_i$ 的最小 $j$。[Pressure](Pressure.lean) 与 [Convex](Convex.lean) 利用更低各层不满足该式以及 $Q_i$ 的离散凸性，给两个前驱找到层号 $u,v$，使 $2(y-\ell)\le u+v+2$。[Uniform](Uniform.lean) 对前缀长度归纳，在层号均小于 $J$ 时证明 $Q_i(y)>\operatorname{codim}W+B$ 蕴含 $S_r(W)\ge A_y$。[Geometric](Geometric.lean) 取 $A_y=g\beta^y$，$\beta^{\ell+2}=2$，$h=\lfloor A_y/D_0\rfloor$，利用算术几何平均不等式和余量吸收移位损失。

[Trim](Trim.lean) 去掉最高的 $N$ 个枢轴。[FirstPair](FirstPair.lean) 对第一对门批次直接把移位包含与宽度比较，产生 $s$ 个独立行。此处无需单列原稿的通用扰动不等式。后续 $t$ 轮使用已有的 $3/2$ 增长估计。[Terminal](Terminal.lean) 在 $m-2a$ 处切开程序，由剩余预算排除过大的独立族。由此在 $[a,m-3a)$ 上排除超过层数上限的分配。[Potential](Potential.lean) 对 $\sum_{j<J}\ell(L_j-z)^2$ 逐次作差，[Finite](Finite.lean) 在其显式参数条件下给出任意实数 $z$ 的有限界
$$
 (2\ell z-2d_0-\ell)(m-4a)-J\ell z^2+r\le m^2+4m+1 .
$$

[Frame](Frame.lean) 与 [Eventually](Eventually.lean) 取 $x=m/T^{12}$、$g=xT^2$、$D_0=\lceil xT^6\rceil$、$B=\lceil3xT^9\rceil$、$d_0=\gamma xT^{11}$、$N=\lceil CxT^{11}\rceil$、$a=\lfloor\gamma m\rfloor$、$s=\lfloor x\rfloor$、$t=\lceil13\log_2T/\log_2(3/2)\rceil$、$J=\lfloor2(\ell+2)T\rfloor$，目标层为 $J-j$。$C,\gamma,\ell,j$ 在 $m$ 前选定，满足 $C\gamma\ge8$ 等条件。[Profit](Profit.lean) 令 $z=xT^{11}/(2(\ell+2))$，得到费用主项系数 $\ell(1-8\gamma)/(2(\ell+2))-2\gamma$。对给定 $c<1/2$ 可先选正小量 $\gamma$ 和足够大的 $\ell$ 使该系数严格超过 $c$。

## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/ShiftProfiles/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、20 个 CutRanks、29 个 ReverseBounds、43 个 TaperedConstruction、31 个 Variations，再通过[公共校验器](../verify_package.py) 检查本包。上游 158 个模块及本包 36 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 394 条局部声明，含 326 条定理常量及 134 条源码具名证明。377 条依赖 `Classical.choice`、`Quot.sound`、`propext`，11 条不依赖公理，5 条依赖 `propext`，1 条依赖 `Quot.sound`、`propext`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|36 个 Lean 源与 check.py 的文件名到摘要映射| `2e881a8da0ea35e4acf34641534d10b59b99200f53934379ee3b7780bf433c8d` |
|158 个上游模块名到摘要映射| `75ade998702b149540239323efa9a165a0054b6c837c6410b342ca410041346f` |
|check.py| `18b7b3e1778a9123ae9debc87b7dda1f8136c8c96517ae08fd178c2ef71d13cc` |
|[AUDIT.json](AUDIT.json)| `e76414f74c0a1dd183b43511dde270fadf0d0c14e918b0bfdd8a4d24eb108ee8` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `9e2d8a0bad70a1feca0c01db6f6c3c7d276b07ac062de203dd5b976a2a8d6259` |
|可用 --report 复算的逐项记录| `5f06ffb75e69f13a61fd98832ac32f5110abdd4c916b564202f631d4290edb75` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
