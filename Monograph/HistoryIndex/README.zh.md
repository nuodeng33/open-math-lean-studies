# 第一章　恰 32 次输出的全部 89 条带标签历史

本包是 [Histories](../Histories/README.zh.md) 的独立下游，基于 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [classification.md](../../MultiplicationBudget/degree32/classification.md)。命名空间为 `MultiplicationBudget.Histories.Index`。完整列表见 [HISTORIES.tsv](HISTORIES.tsv)，查询结论见 [Main.lean](Main.lean)。

**计数对象**　从实多项式 $1,X$ 出发，每步的两个因子都须属于此前的可用实线性空间。只在每一次乘法内部交换因子，使其自然次数按非降顺序记录。先后顺序、重复、冗余、常数乘法和未使用的末门都保留。考虑至多六次乘法且存在恰 32 次读出的标签序列。`feasible_card` 对这个集合直接证明 `ncard = 89`。`five_and_six` 细分为五门 1 条、六门 88 条。这个计数不按电路等价或输出去重，也没有判定三族并是否稠密。

`index_program_iff` 双向连接有限列表与实际程序像非空。`index_nodup` 检查没有重复项。`index_witness` 给每一条历史一份保留全体因子的合法程序，读出的多项式可以统一取 $X^{32}$。因此同一个输出点可出现在全部 89 条历史中。

## 逐项查表

`query h` 返回一项有证明的多项式覆盖参数上界。`query_absent` 证明返回 `none` 当且仅当长度超过六或该标签无法产生恰 32 次输出。`query_spec` 给出实际程序、`Covered`、开像判据及被排除族的闭包空内点。`query_obstruction` 对全部上界小于 33 的行给出同一个非零多项式，在所有这些行的输出闭包上为零。

|标签类别|条数|判定依据|
|---|---:|---|
|五步翻倍|1|五门达到 32 次必步步翻倍|
|严格增长至 32|20|沿用上游已证明的逐因子对表|
|常数或零因子|27|每个允许位置都保留零次标签|
|重复已有正次数|15|高度依次为 2、4、8、16、32，各有 5、4、3、2、1 个位置|
|不增长且两个正次数不同|20|移动该门可得到上游排除的某一严格增长历史|
|末门越过 32|6|最后一个因子对为 $(a,32)$，$a=1,2,4,8,16,32$|

|覆盖参数上界|25|28|30|31|32|33|
|---|---:|---:|---:|---:|---:|---:|
|历史数|39|10|10|10|17|3|

`price_check` 在内核中核对分布。33 对应原稿 A、B、C 三族，在本文件表格中为第 13、15、16 行，因为最前面另列一条五门历史。其他数字没有最小性声明。`constant_five` 与 `overshoot_five` 分别删去冗余门和过高末门，得到上界 25。`extra_bound` 对重复项按实际重复高度计费，对两个不等的正次数取当前位置上界与移回严格历史后上界的较小者。重复 4 继承上游从原稿 29 改进到 28 的估计，八次项后的乘法可从八个原始因子槽压到七个系数槽，详见[直接分解](../Histories/README.zh.md)。

## 插入位置与去重

[Insertion](Insertion.lean) 与 [Exhaust](Exhaust.lean) 从实际历史证明以下判据。给五步翻倍
$$
 (1,1),\ (2,2),\ (4,4),\ (8,8),\ (16,16)
$$
在第 $j$ 次翻倍后、下一次翻倍前插入一门，$0\le j\le5$。$j=0$ 表示最前，$j=5$ 表示最后。所有且仅有以下次数对可行
$$
 a\le b,\qquad a,b\in\{0,2^0,2^1,\ldots,2^j\}.
$$
`Fits.realize` 对正次数因子取对应单项式，对零次因子可以**独立取任意实常数**。Lean 的 `natDegree` 将零多项式也记为 0。因此 $(0,b)$ 同时允许 $0\cdot X^b$ 与 $1\cdot X^b$，两次运行的乘积自然次数可能不同。证明仅在两个因子自然次数都为正时直接用次数可加性。

对任意长度六的实际程序，上游 `inspect` 要么找到严格增长至 32 的路径，要么切出一门不增长的操作，或一个可以忽略的过高末门。`cut_extra` 即使在乘积冗余时也保留该门的标签。其余五步的次数必须步步翻倍，因为漏掉一次增长就无法到达 32 次。由此只需保留满足 $a+b\le 2^j$ 或 $j=5$ 的规范插入。这里“不增长”只比较最大可用次数，仍可能增加线性空间的维数。

|先前翻倍数 $j$|0|1|2|3|4|5|合计|
|---|---:|---:|---:|---:|---:|---:|---:|
|全部可行插入位置和次数对|3|6|10|15|21|28|83|
|规范插入|2|4|7|11|16|28|68|

[Collision](Collision.lean) 逐项核查另外 15 种。5 种是将 $(2^j,2^j)$ 放在相同因子次数的一步翻倍前，所得标签与紧接该步之后插入相同。其余 10 种是两个正次数不同、其中较大者为 $2^j$ 的先增长情形，已各自进入被排除的严格表项。故 83 种插入方式给出 78 个不同标签，其中 10 个与严格表重叠。用规范插入可直接算出 $1+20+68=89$。

## 次数重复与真正增加方向

[Redundant](Redundant.lean) 中的 `Step` 包含实际前缀状态 $V$、两个因子 $f,g$ 的成员关系和次数。`Step.old_necessary` 和 `Step.new_necessary` 对任意这样的实际状态给出必要条件。[Novel](Novel.lean) 中的 `old_iff`、`new_iff` 同时给出充分性。`Realized.program` 还原实际有序因子列表及原位置状态，保留恰为 $X^{32}$ 的读出。对 68 个规范插入位置有
$$
\begin{aligned}
 \text{可使 }fg\in V &\iff a=0\ \text{或}\ (a=b,\ a+b\le2^j),\\
 \text{可使 }fg\notin V &\iff 0<a,\ 1<b .
\end{aligned}
$$

- 常数或零因子总给出旧空间的元素。第一次真实翻倍后，$V$ 已含全部二次以下多项式。`all_quadratics` 用已有二次生成元消去任意二次项的首系数，故重复 2 必然冗余。
- 设重复高度为 $2a\ge4$。取单项式翻倍的前缀。$X^aX^a$ 已在 $V$，而 $X^a(X^a+X)-X^{2a}=X^{a+1}$ 不在 $V$，因为 $a<a+1<2a$，前缀中的正次数只能是二次幂。`repeated_new` 证明这一构造适用于全部允许的后移位置。它说明可真正增加线性方向，不断言输出必须使用该方向。
- 两个不等的正次数之和严格位于相邻二次幂之间，不可能是旧空间中非零元素的次数。末门越过 32 时，乘积也一定是新方向，但恰 32 次读出必须忽略它。

`options_correct` 和 `option_totals` 核对表的 `product` 列。`old` 共 32 项，乘积必已可用。`both` 共 10 项，存在两类不同的合法实现。`new` 共 26 项，乘积必带来新方向。五门和严格表行没有标记插入门，因此填 `-`。文件中的 `a*b` 描述两个因子的次数，`after_doublings` 是上述 $j$。

## 独立复算与内核复跑

从仓库根运行以下命令即可使用 Python 3.10 或更高版本的标准库复算，无须 Lean 编译对象。

~~~sh
python3 -B Monograph/HistoryIndex/history_index.py
python3 -B Monograph/HistoryIndex/history_index.py --lookup '1*1,2*2,4*4,4*8,4*12,16*16'
python3 -B Monograph/HistoryIndex/history_index.py --lookup '1*1,2*2,2*2,4*4,8*8,16*16'
python3 -B Monograph/HistoryIndex/history_index.py --tsv
~~~

[整数脚本](history_index.py) 从 $\{0,1\}$ 开始，对单项式的所有可用次数对逐层搜索并插入和。只用剩余全部翻倍仍无法达到 32 这一条件剪枝。凡最终可读出单项式 $X^{32}$ 的路径均记录。列出全部路径后再按首次不增长或过高末门分类，独立计算空缺系数数、特殊的 $6$ 次自乘和形式次数四的高项估计。脚本可交叉检查数值与表次序。由一般实程序到此单项式搜索结果的完备性由 Lean 定理保证。

脚本还在每个规范插入位置实算稀疏整数多项式的乘积。零次因子取 $0,1,-1$，正次数因子取 $X^a$ 或加减一个旧空间中次数更低的单项式。卷积后剔除相消为零的系数，用剩余次数集合判断乘积是否在单项式前缀的跨度内。共检查 2414 对实际因子，68 行中观测到的类别全部与表内标志一致。一般实参数下的不可能性仍由 `Step.old_necessary` 和 `Step.new_necessary` 给出。

[检查脚本](check.py) 使用两个**已经独立核验并保留**的上游目录。`CORE_BUILD` 为 [Legacy4371](../Legacy4371/README.zh.md) 的 `--build-dir`，`HISTORIES_BUILD` 为 [Histories](../Histories/README.zh.md) 的 `--build-dir`。采用 Ubuntu、Lean 4.37.1、上游锁定的 Mathlib 和单线程。命令如下。

~~~sh
work=$(mktemp -d)
python3 -B Monograph/HistoryIndex/check.py \
  --core-build "$CORE_BUILD" --histories-build "$HISTORIES_BUILD" \
  --build-dir "$work/proofs" --report "$work/decls.json" \
  --replay-lock "$HOME/mf25-4371/heavy-replay.lock"
~~~

共用锁文件的父目录需已存在，单独运行可省略 `--replay-lock`。脚本为每次 `leanchecker -v HistoryIndex.<模块>` 单独持锁。所有新增 Lean 源码均通过 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 检查。[Audit.lean](Audit.lean) 导入九个本地证明模块，对全部 213 个常量核对 `collectAxioms` 与 `#print axioms`，只许 `propext`、`Classical.choice`、`Quot.sound` 的子集。另有 63 个具名定理或引理的逐项清单。审计模块使用 `meta import HistoryIndex.Main` 向解释器提供表格计算所需的实现，输出 Lean 侧的 89 个标签及上界和 68 个插入标志，与独立枚举逐项比较。运行输出用于交叉检查，不参与 Lean 证明。

默认复跑核对 [AUDIT.json](AUDIT.json)、[DECLARATIONS.tsv](DECLARATIONS.tsv) 与 [HISTORIES.tsv](HISTORIES.tsv)，维护者使用 `--record` 可重新记录三份快照。每份源码摘要先把 CRLF 规范为 LF。两包源码总摘要均对从文件名到小写 SHA-256 的映射按键排序，用紧凑 JSON 和 UTF-8 编码后再取 SHA-256。上游 Histories 源码包括全部 23 个 Lean 模块及 `check.py`，总摘要为 `5ef3a712be25b0528ab56c3499bec1896faa8470d054a7d7d39b996d8e2ddc53`。本包记录 10 个 Lean 模块及两个 Python 脚本的指纹。脚本对上游目录核对源码、审计记录及对象是否存在，本轮内核重放范围限于下游十个模块。
