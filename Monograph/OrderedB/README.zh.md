# 有序 B 的独立判定路线

**已确定的部分。** 旧式漏掉的两列从原始乘法门就能分离。只强制其中一列的误差为零，输出就已落在某个非零有理多项式的零集内。若强制两列同时为零，任选三十个中心化输出坐标都有非平凡多项式关系。两个明确的正则点附近都有非空实开集，其中每个目标都由实际有序 B 程序达到，且所有原像都不满足旧限制。

**待定的部分。** 这里直接定义了原有序 33 参数图的有限正次数 $N$，证明了 $N$ 为奇数时 $d(6)=32$。本包没有计算 $N\bmod 2$。旧错误排除了受限切片作为一般纤维模型的用法。已保留两列的修订稿仍须另行核验，不能把漏掉的参数个数当作漏掉的解数。

## 原件

固定历史树 `ebd7f53001554bc0566b20fc881f3adabeaf2797`，下列原件位于该树的 `MultiplicationBudget/degree32/synthesis/`。为保持研究树只读，可用 `git show 提交号:完整路径` 复查。

|原件|位置与作用|
|---|---|
|[inputs/five-d/verify.py](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/inputs/five-d/verify.py#L92-L108)|第 92–108 行，33 个有序门参数及末十二次因子，blob `ac69a7f9b421af63b3aeff4a67ceff565eb2b376`。|
|[reflection-finite-d.md](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/reflection-finite-d.md#L34)|第一节式 (1) 前的四次因子唯一性，已撤回。blob `066897604e4c0768027a136ab9f8c807d0510fee`。|
|[reflection-free-rows.md](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/reflection-free-rows.md)|第一至四节，勘误、点值、两个自由平移和十一行，blob `fcc259b139756067918732d170459cbd58deaf13`。|
|[b-parity.md](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/b-parity.md)|首节原域次数，第二节的有序约定。两次反射及其无穷远质量没有作为本包前提。|

本包的 [Legacy4371](../Legacy4371/README.zh.md) 依赖沿用固定研究快照 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。审核记录中的 `research_snapshot` 指这个核心版本。下列声明省略前缀 `MultiplicationBudget.OrderedB.`。

## 03-OB-1　实际门与两个偏移

[Raw](Raw.lean) 的 `coefficients`、`raw_wire` 把有序槽装入 35 权重的真实乘法程序。`raw_budget` 给出六门和最高 32 次的界。没有交换取商。[Top](Top.lean) 的 `raw_top` 证明输出的第 32、31 次系数依次为 $w_{32}$、$8w_{32}w_0$，下标从零开始。首一中心目标迫使 $w_{32}=1,w_0=0$。任取其余 31 个参数，记 $u=w_{10}$，$v=w_9$，另 29 个按原顺序记为 $z$。由 [Center](Center.lean) 的 `centered_raw`，这就是 [Gates](Gates.lean) 的 $Y(z,u,v)$。

$D$ 是末门的十二次因子加上输出中二十次寄存器的系数 $w_{31}$，$J$ 是第五门的首一八次因子。二者都不依赖 $u,v$，次高项都为零。第五门改变的第一因子只多了 $sX^2+rX$。在末门与末读出合并后，由分配律得
$$
Y(z,u+s,v+r)-Y(z,u,v)=D J(sX^2+rX).
$$
因此第 22、21 次项分别只增加 $s,r$，更高项不变。对任意目标多项式 $y$，这两个参数必分别等于 $[X^{22}](y-Y(z,0,0))$、$[X^{21}](y-Y(z,0,0))$。[Slice](Slice.lean) 的 `reduceFiber` 和 `fiber_card` 给出双向还原与点集基数保持。具体 $y$ 无正则性要求，也允许原像为空。

## 03-OB-2　为何旧限制删去一般原像

作两次首一除法。记 $V=(Y\div D)\div D$，$P=(Y\div D)\bmod D$，$W=D\div V$，$L=D\bmod V$。定义
$$
 A=V_6,\quad h=V_3-AW_1-V_5W_2+2 W_2 W_1,\quad \alpha=w_{12}-w_{24},
$$
$$
 e_2=P_{10}+\alpha L_6,\qquad e_1=P_9-\alpha(Ah-L_5).
$$
这里的 $\alpha$ 可直接从两个十二次操作数的八次系数差读取，不用除以 $h$。撤回的三行同时要求 $P_{11}=\alpha h$ 和 $e_2=e_1=0$。我们只对后两条作限制，得到的排除也适用于同时加上第一条的旧系统。

由 [Shift](Shift.lean) 的 `quotient_change`、`residual_change`，$Y$ 改变时 $V,W,L,h$ 保持不变，余式 $P$ 恰好增加 $J(sX^2+rX)$。其次数至多十，故 $P_{11}$ 也不变。由 `freely`、`exists_unique_errors` 得到
$$
 (e_2,e_1)(z,u+s,v+r)=(e_2,e_1)(z,u,v)+(s,r).
$$
这个结论允许 $h=0$ 或 $\alpha=0$。两误差同时为零等价于 $u=-e_2(z,0,0),v=-e_1(z,0,0)$。这些是多项式，因为两次除式都是首一。[Substitution](Substitution.lean) 证明从符号系数代入任意具体系数时，上述运算都相容。

[Generic](Generic.lean) 的 `any_thirty` 用多项式环超越次数得到任意三十个输出坐标的关系。更强的 `generic_exclusion` 将只删一列的两张三十参数图各自的消失多项式相乘，得到一个非零有理多项式。其非零处每个原像的两项误差都非零。这里的目标空间是首一中心化的第 0 至 30 次系数。一般目标能否实际达到由下节另证。

## 03-OB-3　两侧的正则点

[Witness](Witness.lean) 的第一点来自原稿。第二点仅把 $(w_{10},w_9)$ 由 $(0,-2)$ 改为 $(2,-5)$。两个点的 $h=-5$、$\alpha=1$，两份输出不同。下表中的行列式均按模 101 取值。两点都对**全 33 参数原图**计算雅可比。

|原点所在范围|$(e_2,e_1)$|0 至 32 取样值的雅可比|系数雅可比|
|---|---|---:|---:|
|旧切片之外|$(-2,3)$|28|99|
|旧切片之内|$(0,0)$|7|50|

[Jet](Jet.lean) 的 `sample_matrix` 从原门逐项求导。[OffPoint](OffPoint.lean) 和 [SlicePoint](SlicePoint.lean) 各核对 1089 项导数和三角分解，包含第 0 与第 32 行的交换。[Local](Local.lean) 的 `strict_matrix` 给出实导数和系数到取样的矩阵等式。Vandermonde 行列式模 101 为 87。[Regular](Regular.lean) 的 `certificate` 给出两个原图行列式的非零性、以分母模 101 可逆的整数比表示的余数和输出邻域。独立的 [Python 脚本](independent.py) 用中心差分与整数消元另算原表。

[Dominance](Dominance.lean) 的 `missed_open_image` 说明上述每个中心目标的任意邻域内，都包含一个非空实开集，全部目标可由真实 B 程序达到，且全部首一中心原像的两误差都非零。这没有声称见证点本身是唯一原像。

## 03-OB-4　原有序函数域与奇数的后果

[FunctionField](FunctionField.lean) 以 33 个独立参数为有理函数域 $L=ℚ(w_0,…,w_{32})$ 的生成元。令 $F_i=[X^i]\operatorname{raw}(w)$，定义 $K=ℚ(F_0,…,F_{32})⊂L$ 和 $N=[L:K]$。每个符号参数恰用一次坐标，没有用无序商代替 $L$。由 `independent_dense`，在实系数空间的任意非空开集可找到对有理数代数独立的坐标。这来自 Baire 定理和非零多项式不能在实开集恒零。由原程序的实开像及系数代入相容性，得到 `family_independent`。$F_i$ 构成超越基。$L$ 在 $K$ 上代数且作为域有限生成，故 `degree_finite` 和 `degree_positive` 成立。

[OddDegree](OddDegree.lean) 不需要假设某个特殊纤维已经正则。若 $N$ 为奇数，每个代数独立实向量 $v$ 都给出嵌入 $K\hookrightarrow ℝ$，将 $F_i$ 逐个送到 $v_i$。把这个嵌入视作到复数的嵌入。因特征零且扩张有限，恰有 $N$ 个延拓到 $L$ 的复嵌入。复共轭作用在这个有限集上，奇数保证有不动点。由 `odd_extension` 得到实嵌入。`odd_raw` 代入原程序，得到该目标的真实有序逆。代数独立保证最高系数非零，故逼近者均为恰 32 次。最后 `dSix_of_odd` 与 `even_of_thirty` 给出
$$
 N\text{ 为奇数}\ \Longrightarrow\ d(6)=32,
 \qquad d(6)=30\ \Longrightarrow\ N\text{ 为偶数}.
$$
两条是互为逆否的同一方向。一般实纤维的实点数为偶数可以等于零，也可以为正。此外 A 与 C 都可能补上 B 的缺口。本包不从 $N$ 偶推出 $d(6)=30$。

## 复现与边界

本轮使用 Lean 4.37.1，依赖固定为 [Legacy4371](../Legacy4371/README.zh.md) 的版本。先保留已经复核的核心目录为 `CORE_BUILD`。在仓库根目录执行

~~~sh
work=$(mktemp -d)
python3 -IB Monograph/OrderedB/independent.py
python3 -B Monograph/verify_package.py OrderedB --core-build "$CORE_BUILD" \
  --build-dir "$work/fresh" --report "$work/ordered-details.json"
~~~

复算是从源文件重建本包的 19 个模块，统一使用 `--trust=0`，禁用自动隐式参数，警告视为错误。各自从导入环境重放 19 次。核对 [1,038 项本地常量的打印记录与公理并集](AUDIT.json) 以及 [241 项具名证明](DECLARATIONS.tsv)。仅使用 propext、Classical.choice、Quot.sound 的子集。样本 LU 的行验证包含在清单中。计数没有换算为数学命题比例。脚本独立按系数卷积、中心差分与整数消元复算，不参与内核证明。

本包没有把未完成的反射排偶结论加入 Lean 前提。另一条[历史论证的审查路径](../ABC/B_PARITY_AUDIT.zh.md)与本包严格分列。
