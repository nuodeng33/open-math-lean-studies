# 第一章基础定理的独立数学审计

## 第三关结论

**本次通过 01-M、01-30-Q、01-30、01-31 的精确成本部分、01-D 和 01-ABC 的输出覆盖与稠密等价。** 在下列固定材料中，未发现这些结论需要额外的非退化条件、数值近似假设或未证明的稠密性假设。下表只评价数学语义及论证。

|项目|核准的量词和结论|迁移后的出口|
|---|---|---|
|01-M|对任意域、任意只含一次以下多项式的初始线性空间，任意至多六门程序的输出自然次数落在指定集合中。只给必要条件。|[degree_allowed_at_most_six](../Legacy4371/MatrixCertificates/MultiplicationDegree.lean#L205)|
|01-30-Q|每个距离 $X^{30}$ 至多 $2^{-56}$ 的目标都有半径 $2^{-31}$ 的闭立方内的实参数解。三个原稿上界及预条件器单射成立。|[Degree30.Paper](../Legacy4371/MatrixCertificates/Degree30Manuscript.lean#L81)|
|01-30|对每个实系数、次数恰为 30 的多项式，存在六门程序，任意程序至少六门。|[minimal_cost_degree_thirty](../Legacy4371/MatrixCertificates/Degree30Result.lean#L19)|
|01-31 精确成本|对每个实系数、次数恰为 31 的多项式，存在七门程序，任意程序至少七门。|[minimal_cost_degree_thirty_one](../Legacy4371/MatrixCertificates/Degree31Result.lean#L22)|
|01-D|按实数同次欧氏稠密性定义的最大次数属于 $\{30,32\}$，取 32 当且仅当 32 次同次稠密。|[dSix_eq_thirty_or_thirty_two 及后续等价](../Legacy4371/MatrixCertificates/MultiplicationDichotomy.lean#L58)|
|01-ABC|存在一个统一的非零多项式，所有不在三图并集内的次数恰为 32 且至多用六门的输出都使其为零。三图并集在首项非零处稠密等价于 $d(6)=32$。|[cover_with_hypersurface 及两条等价](../Legacy4371/MatrixCertificates/MultiplicationClassifyResult.lean#L42)|

表中声明省略前缀 `MultiplicationBudget.`，末行另含 `Classify32.`。**未据此判定 $d(6)$ 的具体值。** 本报告没有重新进行 Lean 全量编译、公理打印或内核重放，也不替代第四关独立盲审。

## 核查对象与版本

- 固定研究提交为 `084c682fdabdd61b3dacb44b6bfecb195a22f322`，原 `MatrixFormal` 树为 `6e996dd0fe31e449994d1fc7e078f471beb252dc`。数学依据为 [30 次原稿第 40–167 行](../../MultiplicationBudget/degree30/manuscript.tex#L40-L167)、[原始证书](../../MultiplicationBudget/degree30/certificate.json) 和 [32 次分类原稿第 3–61 行](../../MultiplicationBudget/degree32/classification.md#L3-L61)。三者的 Git 对象依次为 `8aca62aba18b2c6c24008ea14ceebf4898040062`、`1613c4ac62085ab56f750c0c8303f383f4657c8b` 和 `b038fb1432970fed7a4d893c8cb1328029a3c06f`。
- 审计开始时执行 `git write-tree` 得到暂存树 `c262ca1799960f55a31e515ce1db56071d7c172a`，`Monograph/Legacy4371` 子树为 `d4d2703f8d1d7be86f419261ec0ac76c362e08b3`，其 `MatrixCertificates` 子树为 `fcc1b5a38d284a62d1e0e9ee26bca4c09ddda895`。核对期间通过 `git show <树>:<路径>` 读取对象。相对链接用于导航，后续版本若有变动以本节对象为准。
- 此子工程有 90 个原模块、一个新增的 `Degree30Manuscript` 模块和两个根文件。按[逐声明台账](../Legacy4371/DECLARATIONS.tsv)记录的原件与移植行号，独立提取定理头到最外层 `:=`。去掉行末注释并归并空白后，487 条历史定理中 479 条一致，8 条只改了未用形参名前的下划线。42 条新增定理由 31 条行界和 11 条定量模块定理组成。核对节级变量行时，`MultiplicationThirtyRel` 对四条私有辅助引理显式省略未用的运算类，`chart_rel` 的运算要求仍完整。对四个 `*Data` 文件忽略模块包装、注释、格式和 `private def` 的可见性差别后，数据定义文本一致。以上是源码核查，不推断两版内核项逐字相同。

## 1. 模型、次数与两项下界

[原稿第 40–55 行](../../MultiplicationBudget/degree30/manuscript.tex#L40-L55)与[第 128–167 行](../../MultiplicationBudget/degree30/manuscript.tex#L128-L167)采用的初始空间是 $\operatorname{span}_{\mathbb R}\{1,X\}$。[Computes](../Legacy4371/MatrixCertificates/MultiplicationDegree.lean#L20) 在第 $k$ 门任选当前空间 $V$ 中的两个多项式 $f,g$，下一空间是 $V+\mathbb Rfg$，最后在整个空间中自由读出。由门数归纳，这与逐次保留所有旧寄存器及其任意实线性组合一致。常数因子产生的乘积已经在 $V$ 内，可以免费吸收。允许冗余门也容许用零乘积补足门数，因此只计非标量乘法的最小值与此定义一致。没有对中间寄存器另加终点次数限制。该模型评价形式多项式，某个固定矩阵的低次最小多项式关系不属于这里的下界。

### 如何覆盖抵消

取 $S$ 为包含可用空间中所有自然次数的有限集合，零多项式按 0 次处理。历史中每个正次数对 $(a,b)$ 都必须有 $F,G,FG\in V$ 作见证。[step_cover](../Legacy4371/MatrixCertificates/MultiplicationDegree.lean#L113) 对任意 $v+c\,fg$ 分情况。

1. 常数因子或零因子没有增加空间。正次数因子的乘积次数为 $a+b$。若这是新次数，且 $c\ne0$，旧项无法抵消该乘积首项。若 $c=0$，读出保持原样。
2. 若该和已经在 $S$ 中且因子对未记录，容许所有 $0,\ldots,a+b$。这也涵盖旧项次数更高时保留旧次数的情况，因为原 $S$ 始终保留。
3. 若有相同次数对的早先见证，按首项系数消去，写 $f=\alpha F+u,\ g=\beta G+w$。令 $a^-,b^-$ 是 $S$ 中小于各自次数的最大值。消去后的两项仍在 $V$ 中，即使为零也有自然次数界。恒等式 $fg-\alpha\beta FG=ug+\alpha Fw$ 的右边次数至多为 $\max(a^-+b,a+b^-)$。把旧乘积吸收进 $v$，再容许界内的每个次数，即已覆盖任意多层降次。这里不要求 $S$ 中每个次数都能由旧空间实现。

迁移版在 [safe_sound](../Legacy4371/MatrixCertificates/MultiplicationDegree.lean#L181) 中把反序乘积用交换律改成正序，再同时传入相同次序的覆盖和历史见证。若只排列数对却不交换见证，将无法证明重复对的界。这里这一步成立。

我按原稿遍历有序对，又按移植版遍历非降对。两轮都不剪枝，按 $(S,H)$ 去重。含常数的次数对永远先走常数分支，无须记入历史。六门后分别有 53,716 和 5,274 个状态，次数并集均为

$$
\{0,\ldots,28\}\ \cup\ \{30,32,33,34,36,40,48,64\}.
$$

每轮均保留常数转移，所以也覆盖少于六门的程序。至多五门不可能输出 30 次，还可直接由[追加乘积](../Legacy4371/MatrixCertificates/MultiplicationLower.lean#L34)反证。若五门以内已有次数 30 的 $p$，追加 $Xp$ 会在六门内得到次数 31。31 次本身已被排除，故其下界是七门。

**反例测试。** 先平方五次得到 $X^2,X^4,X^8,X^{16},X^{32}$，第六门生成 $(X^{16}+X)^2$，减去 $X^{32}$ 得 $2X^{17}+X^2$。过早禁止超过 17 次的中间量或禁止重复最高次数对，都会漏掉这个合法程序。反过来，若把第二个 $16+16$ 当作无历史的新碰撞，过宽的集合会误留 31。另一个陷阱是截断，五次平方得到的 $(1+X)^{32}$ 含非零的 31 次项，但舍弃最高项并非免费读出。

## 2. 三个原稿数值界怎样覆盖所有 30 次目标

### 数据和运算

[原稿第 74–120 行](../../MultiplicationBudget/degree30/manuscript.tex#L74-L120)的头次数对为 $(1,1),(2,2),(4,4),(2,8),(10,10),(10,20)$。JSON 中是按常数寄存器从 0 起编号的头索引。六门分别消耗 $0,2,4,4,8,9$ 个因子权重，再用 8 个读出权重。共 35 个权重中，固定索引为 $3,15,16,19$，其余 31 个按 `index` 给定的顺序变化，末项读出权重 34 也可以变化。`slot` 是该列表在活动指标上的逆映射。

独立复算从 JSON 的 分母 $2^{48}$出发，以 $D=2^{80}$ 为公共分母。逐项验证了 [MultiplicationThirtyData](../Legacy4371/MatrixCertificates/MultiplicationThirtyData.lean) 中 35 个中心、35 个槽位、$31^2$ 个预条件器分子、31 个中心值区间和 $31^2$ 个割线区间的上下端点。预条件器和中心的分子均应左移 32 位。原 JSON 的 SHA-256 为 `8ac96271d7e413a2aae533a6b19cb980eeb8cdea937875a95dc9d1efccc2bb64`。

复算用普通全卷积，逐寄存器同时传递中心区间、整盒取值区间和 31 个割线坐标。每次区间乘法取四个端点乘积的极值，除以 $D$ 后分别向下、向上取整，包括负数。另用精确有理数验证中心真值和 31 条坐标轴上正负端点对应的全部割线系数均在相应区间内。有限抽测的用途是查找转置、尺度和舍入错误。全域结论来自下述不等式。

[MatrixCertificates.Dyadic.Covers 的语义](../Legacy4371/MatrixCertificates/Interval.lean#L123)先固定立方内**任意一对** $x,z$，再为每个输出挑选一整行割线系数。乘积按

$$
f(x)g(x)-f(z)g(z)=(f(x)-f(z))g(x)+f(z)(g(x)-g(z))
$$

传播。逐行合并得到同一对点的 $F(x)-F(z)=S(x-z)$。两点可以重合，不需要除以坐标差，也不要求多个标量函数在同一个中间点达到各自的导数。[change_bound](../Legacy4371/MatrixCertificates/IntervalBounds.lean#L74) 使用 $I-RS$，行是输入偏移坐标，列也是输入偏移坐标。对每行先将绝对值上界相加，再取最大，才控制最大范数。

|量|以 $1/D$ 为单位的上界分子|达到该区间上界的行，从 0 起|
|---|---:|---:|
|$\lVert R(F(0)-e)\rVert_\infty$ 的区间估计 $E/D$|3066595643|29|
|$\lVert R\rVert_\infty=U/D$|167016826351374710297591808|27|
|$\lVert I-RS\rVert_\infty$ 的统一估计 $L/D$|150535536026752455641|9|

这里 $e$ 是 $X^{30}$ 的系数向量，三个最大行不同。以 $r=2^{-31}$、$\eta=2^{-56}$ 及 $H_y(x)=x-R(F(x)-y)$ 记，则对 $\lVert y-e\rVert_\infty\le\eta,\ \lVert x\rVert_\infty\le r$ 有

$$
D\lVert H_y(x)\rVert_\infty
\le E+U\eta+Lr
=\frac{162098489328216396249}{2147483648}
\le75482991212<562949953421312=Dr.
$$

这是上界，没有主张存在同时达到各行极值的目标。$L<D$ 给出严格收缩，且差分中 $y$ 消失，所以收缩估计允许任意 $y$。映入闭立方和解的存在才需要目标半径限制。

### 从固定点到原目标

[预条件器单射](../Legacy4371/MatrixCertificates/IntervalBounds.lean#L124)可用任意一个被包围的实矩阵 $S$，例如两点同为 0 时取得的矩阵。若 $RSv=0$，则 $v=(I-RS)v$，由严格收缩知 $v=0$。有限等维下 $RS$ 满射，因而 $R$ 满射且单射。这里没有把复合映射的单射直接误推到左因子。独立消元得到三种行列式在模 101 下的值。JSON 分子矩阵给出 99，改用分母 $D$ 后的分子矩阵给出 86，实际有理矩阵给出 90，均非零。

闭立方是完备的。[固定点论证](../Legacy4371/MatrixCertificates/Degree30Tools.lean#L16)得到 $R(F(x)-y)=0$，由单射得 $F(x)=y$。[Paper.solution](../Legacy4371/MatrixCertificates/Degree30Manuscript.lean#L139) 保留输入偏移和范数界。主结果另经 [all_near_monomial](../Legacy4371/MatrixCertificates/MultiplicationThirtyCertified.lean#L13) 调用同一通用求根定理的较宽参数。其三组旧界由新增的[逐行紧界](../Legacy4371/MatrixCertificates/MultiplicationThirtyBounds0.lean#L15)推出。此处两条路径共用已验证的数据及区间语义，主结论没有反过来作为数值证明的前提。

[chart_computes 和 chart_matches](../Legacy4371/MatrixCertificates/Degree30Membership.lean#L54) 把六次卷积落回逐门许可，并证明表长 31，目标次数至多 30 时逐坐标相等即为形式多项式相等，排除了未读出的高次尾项。[coverage_from_chart](../Legacy4371/MatrixCertificates/Degree30Conclusion.lean#L11) 和[缩放定理](../Legacy4371/MatrixCertificates/MultiplicationScaling.lean#L58)进一步把局部证书连接到每个恰 30 次多项式 $p$。设 $a=p_{30}\ne0$，取 $M=1+\sum_{i=0}^{30}|p_i/a|$，$t=\min(1,\eta/M)>0$。则 $q(X)=t^{30}p(X/t)/a$ 的首项系数为 1，其余每项绝对值不超过 $Mt\le\eta$。将六门程序的输入替换为 $tX$，输出乘以 $a/t^{30}$，即可精确恢复 $p$。允许 $a<0$、任意低项为零或系数无统一上界，$t$ 可以随 $p$ 改变。实权重存在性不蕴含有限位表示或数值稳定性。

若 $\deg p=31$，定义 $q=(p-p(0))/X$，则 $\deg q=30$。因 $p=Xq+p(0)$，追加一门和自由的常数读出即得七门。结合第 1 节下界，两项最小成本逐个多项式成立。

## 3. 高次不稠密与 $d(6)$ 的二分

[coefficientOutputs](../Legacy4371/MatrixCertificates/MultiplicationUpper.lean#L165) 先要求存在 $n\le6$ 的完整程序，且输出多项式本身的自然次数为 $r$，再取全部 $r+1$ 个系数。[SixDenseAt](../Legacy4371/MatrixCertificates/MultiplicationDichotomy.lean#L15) 要求首项非零的每个向量都在该集合的欧氏闭包中。对这里涉及的 $r>0$，这正是相对开集 $U_r=\{v:v_r\ne0\}$ 内的稠密性。$r=0$ 时 `natDegree` 还会收进零多项式，所有非零实常数本已可直接读出，因而不影响稠密判定及本次求最大值。允许次数改变的全输出闭包与实 Zariski 闭包需要各自的论证。

对 $r>32$，少于六门或任何一门没有提高最大次数都使最后最大次数不超过 $2^5=32$。其余只有六次严格增长。这时各步可用首一且次数不同的生成元，任意非零线性组合的次数正是带非零权重的最高主元次数。前五门最高次数至多 32，所以输出 $r>32$ 必取最后一门的次数。

[repr_factor 与 include_product](../Legacy4371/MatrixCertificates/MultiplicationNormalizedFactors.lean#L96) 把因子写成常数加缩放后的规范因子。对头索引 $i,j\ge1$，规范因子只需各自更早的非常数生成元，共 $i+j-2$ 个参数。展开乘积后，常数项和交叉项都在旧空间中。若某缩放因子为零，程序只需旧空间，证明使用包含关系，未除以零。最后读出计 8 个权重。每个规范模板从其自由权重到系数都是多项式映射，寻找表示时的除法不出现在模板的正向系数函数内。

我对所有严格增长的无序因子对逐步枚举，保留相同次数列下不同的因子选择，得 2,214 条六步路径。其中终点高于 32 的共 32 条。上界按规范因子的参数个数加 8 计算，尚未用下一节的稀疏修正。

|终点 $r$|路径数|最多参数个数|目标坐标数 $r+1$|
|---:|---:|---:|---:|
|33|2|33|34|
|34|4|34|35|
|36|12|36|37|
|40|8|36|41|
|48|5|37|49|
|64|1|38|65|

这独立核对了 [six_parameter_bound](../Legacy4371/MatrixCertificates/MultiplicationPivotCount.lean#L58)。其他 $r>32$ 没有可能输出。由[代数相关性](../Legacy4371/MatrixCertificates/MultiplicationChartDimension.lean#L16)，每幅低维多项式像都落入非零多项式的零集。固定 $r$ 后模板有限，把关系相乘仍非零。此零集在实欧氏空间中闭。若它包含整个 $U_r$，将关系再乘最高坐标函数，就会得到处处为零的非零实多项式，矛盾。这里使用的是全局代数关系，单凭局部秩不足无法排除稠密性。

因此 30 属于稠密次数集，31 的同次输出集为空，所有大于 32 的次数均不稠密。该自然数集非空、有上界，故上确界属于该集合。这个步骤不要求稠密性对次数向下单调，排除 31 单独也不足以推出上界。

## 4. 三图穷尽的独立核对

### 4.1 分支计数

按[分类原稿第 15–47 行](../../MultiplicationBudget/degree32/classification.md#L15-L47)独立处理。若六步都增长而最终最大次数超过 32，最后的首项无法与此前的任一输出抵消。次数恰 32 的读出只能让末门权重为零，回到五门。若前五门最高次数小于 32，则该分支没有合格读出。若已是 32，则允许回读，如五次平方得到 $X^{32}$，再平方得 $X^{64}$ 而最终只读 $X^{32}$。这也对应 [discard_latest](../Legacy4371/MatrixCertificates/MultiplicationDepthSafety.lean#L24) 和 [overshoots](../Legacy4371/MatrixCertificates/MultiplicationClassifyTree.lean#L113) 中各自不同的旧次数条件。

严格增长且终点为 32 的路径共 20 条。对每一步，设旧次数列为 $d_0=0<d_1<\cdots$。规范乘积减去两个头生成元的乘积后，变化项最高次数不超过

$$
 M=\max\big(\{d_i+d_h:1\le h<j\}\cup\{d_j+d_h:1\le h<i\}\big).
$$

两集合皆空时变化项为零。逐次消掉旧主元后，可自由变化的幂至多为 $[0,M]$ 中不在旧列内的整数个数。取该数与 $i+j-2$ 的较小者。此处只为上界而扩大参数像，利用的是[缺口幂的覆盖](../Legacy4371/MatrixCertificates/MultiplicationSparseGate.lean#L119)。再用以下两项改进。

- 旧次数为 $0,1,2,4,6$ 时，[六次乘六次](../Legacy4371/MatrixCertificates/MultiplicationSpecialGate.lean#L23)的变化中只有六次与四次生成元的乘积可能超过 8 次。其余变化在旧空间外只需 $3,5,7,8$ 次的四个方向，合计至多 5 个参数。
- 初始三次倍增后，规范形可取 $G=X^4+cX^3$，$H=G^2+uX^6+vX^5+wX^3$。若输出在 $1,X,X^2,G,H$ 这五个符号中的普通总次数至多 4，则模去 $X$ 次数至多 22 的低项后，只剩 $H^4,H^3,XH^3,X^2H^3,GH^3$ 的线性组合。额外候选 $G^2H^2$ 与 $H^3$ 的差至多 22 次。前缀 4 个参数加 5 个权重，只能给出 9 参数的最高 10 个系数，另放开 23 个低系数也至多 32 参数。对应 [high_coefficient_relation](../Legacy4371/MatrixCertificates/MultiplicationHighStrip.lean#L140)。普通总次数按每个因子可访问的**全部**生成元取最大，再将两个因子的界相加。这里不能把 $X$ 的一元次数和符号的普通总次数混用。

得到以下分布。参数个数给出维数上界，不能解释成各支恰有该维数。

|参数上界|28|30|31|32|33|
|---|---:|---:|---:|---:|---:|
|路径数|2|4|3|8|3|

剩余三支的共同前四门为 $1\times1,2\times2,4\times4,4\times8$。

|图|第五门|第六门|[wire](../Legacy4371/MatrixCertificates/MultiplicationRank32Model.lean#L17) 分支|
|---|---|---|---|
|A|$4\times12$|$16\times16$|`square16`|
|B|$8\times12$|$12\times20$|`product20`|
|C|$12\times12$|$8\times24$|`product24`|

仅记录主元次数列会出错。例如 A 的第五门若换成 $8\times8$，仍得到相同的 $2,4,8,12,16,32$ 次数列，但该分支满足上述普通总次数界，落在低维部分。

### 4.2 非增长、重复与退化

若只有五步增长，则必须五次都加倍，才能从 1 达到 32。少于五次增长不可能。唯一的额外门之前，正次数主元是互异的二次幂。若额外门不冗余，设其乘积次数为 $d$，两因子都只使用次数低于 $d$ 的生成元。因此可把该门移到所有高于 $d$ 的既有门之前，保留被跨过各门的原表达式。若 $d$ 是新次数，就回到严格增长的分支。若 $d$ 已经出现，要让两个二次幂之和仍为二次幂，只能重复 $d/2+d/2$。两首一乘积相减后只要求次数下降，允许连续多个首项消失，也允许差为零。

|重复倍增的终点|原稿参数上界|审计依据|
|---:|---:|---|
|2|25|重复项已在二次空间内，五次倍增的上界为 $0+1+3+6+8+7$，最后 7 个是读出权重。|
|4|29|若出现新方向，只能补足三次方向，已有全部四次以下空间。其后三次倍增和读出至多 $3+8+10+8$。没有新方向时删掉冗余门。|
|8|31|先用下面的五参数平面覆盖，再加 $8+10+8$。|
|16 或 32|32|每个重复门只需较低主元。自八次前缀起的普通总次数仍至多 4，高十项受共同的代数关系限制。|

重复 8 时，在 $V=\operatorname{span}(1,X,X^2,G)$ 之外，令 $m=(X^3,X^5,X^6)$。第一个八次生成元可写 $G^2+h\cdot m$。另一个由 $V$ 中两因子构成的乘积可写 $e+dG^2+b\cdot m$，其中 $e\in V$。减去 $d$ 倍第一个生成元和旧项后剩 $r\cdot m$，$r=b-dh$。若 $r\ne0$，选一个非零分量归一化，用两个参数表示该方向，再消掉第一个生成元上同一分量，用另外两个参数表示它，连同 $c$ 共五个参数。若 $r=0$，任选方向扩大空间即可覆盖旧空间。[DualEight.planes](../Legacy4371/MatrixCertificates/MultiplicationDualEight.lean#L37)分别处理了非零和全零情形。各图的自由坐标进入正向映射时仍然是多项式。

此处原稿通过重排解释穷尽。Lean 在 [gate_split](../Legacy4371/MatrixCertificates/MultiplicationClassifyTree.lean#L34) 后以包含关系覆盖实际空间。低次前缀允许放入全部对应低次空间，[oct_small](../Legacy4371/MatrixCertificates/MultiplicationOcticComplete.lean#L15) 覆盖八次前缀后的所有不增长乘积，包括常数因子和冗余，后两门按 `generic_budget` 估计，不再要求生成元互异。[depth_sound](../Legacy4371/MatrixCertificates/MultiplicationDepthSafety.lean#L45) 只在确定增长时继续使用相异主元，其他分支直接用次数不够、剩余符号总次数受限或末门可丢弃的论证。由此没有把“恰 32 次输出”暗中加强为“所有门都严格提高次数”。

### 4.3 规范形能否回到真实六门

维数上界允许扩大空间。用扩大后的空间给三图成员资格时，必须能恢复真实电路。[octic_section](../Legacy4371/MatrixCertificates/MultiplicationOcticSection.lean#L20) 对每个实 $c,u,v,w$ 给出这样的恢复。取

$$
 b=(u+1)/2,\quad d=(u-1)/2,\quad S=v-cu,\quad s=bd+cS,\quad
 a=bS-(w+cs),\quad e=S-a.
$$

有 $b+d=u,\ b-d=1,\ a+e=S,\ ad+be-cs=w$。直接展开可得

$$
 (G+aX+bX^2)(G+eX+dX^2)=H+sG+aeX^2 .
$$

$G=(X^2+cX)X^2$ 本身可用第二门得到。第三门的两项偏差可在后续各因子及读出中相应扣掉，含 $H$ 的权重是多少就按该倍数扣掉。这个构造只除以常数 2，故 $u,v,w,c$ 取零等退化情形仍有效。[三个终端恢复证明](../Legacy4371/MatrixCertificates/MultiplicationFinalists.lean#L61) 将这一变换分别传至第五、第六门和最终读出。逆向包含由 [wire_computes](../Legacy4371/MatrixCertificates/MultiplicationRank32Membership.lean#L202)、[wire_degree](../Legacy4371/MatrixCertificates/MultiplicationRank32Coefficients.lean#L42) 及输出首项非零得到，全部 35 个实权重自由，最高次读出权重为零的情形不能冒充恰 32 次输出。

### 4.4 穷尽定理的量词边界

令 $E$ 为恰 32 次、至多六门的输出集，$T$ 为三个完整图的合并输出并要求首项非零。迁移版实际给出

$$
 T\subseteq E,\qquad \exists Q\ne0,\quad E\subseteq T\cup Z(Q).
$$

关键是先选 $Q$，后量化所有程序和参数。[Accounts](../Legacy4371/MatrixCertificates/MultiplicationClassifyTree.lean#L23) 在有限分叉处把各子关系相乘，独立于参数的选择。若 $U_{32}\subseteq\overline E$，而 $U_{32}\setminus\overline T$ 非空，则这个非空开集包含在闭集 $Z(Q)$ 内，与[实多项式在非空开集上恒零即为零多项式](../Legacy4371/MatrixCertificates/MultiplicationChartDiscard.lean#L10)矛盾。逆向由包含关系立即得到。这只在整个开集上给出稠密等价，不能逐点删去 $Z(Q)$。

**应保留的陈述区别。** [分类原稿第 5–13 行](../../MultiplicationBudget/degree32/classification.md#L5-L13)按电路族讨论哪些历史可能有开像。第 4.1、4.2 节独立核对了该计数论证。迁移的 `cover_with_hypersurface` 直接陈述输出层的覆盖。若某个非主导历史产生的多项式另有三图表示，该 Lean 定理可只给出这个三图见证。它不单独导出“每个带标签的其他历史的全部像均落入所选 $Z(Q)$”这一更细的逐历史结论。若台账要求逐个历史的形式化维数上界，还需保留历史标签，证明标签对应的参数像包含及各支维数界。现有输出层定理足以连接到原 $d(6)$ 判据。

## 5. 交叉核查和保留项

作为防止错接图、错排输入的额外检查，我在 [Rank32.origin](../Legacy4371/MatrixCertificates/MultiplicationRank32Model.lean#L42) 取同一个整数参数点，固定从 0 开始的第 29、30 列，对其余 33 列分别加 101，在 $0,\ldots,32$ 处对真实电路做模 $101^2$ 的有限差分。整系数多项式的高阶增量都是 $101^2$ 的倍数，故差值除以 101 后模 101 就是导数。三图采样行列式分别为 $35,85,83$。用此顺序的 Vandermonde 行列式 $87$ 除掉采样变换，系数子式分别为 $48,30,59$，与[原稿表](../../MultiplicationBudget/degree32/classification.md#L7-L13)一致。该参数点的最后一个读出权重是 70，故样点确实具有非零最高次项。

- 非零子式可提升到实数上。逆函数定理给出三图各自的像都含一个非空开集。此次固定树的 [coefficients_open_of_modular](../Legacy4371/MatrixCertificates/MultiplicationRank32Coefficients.lean#L100) 仍带模行列式为单位的前提。本审计不把独立数值复算计作 01-J 的无条件 Lean 装配，也不从开像推断实欧氏稠密性。
- 没有在此包验收 31 次目标的全输出逼近、实 Zariski 闭包、三次系数尾部、Taylor32 完整成本或全书其他章节。相关数据表源码一致本身不足以证明这些结论。
- 本次未追踪研究提交以后的新增结论，未重新执行两版 Lean 构建，未对 Mathlib 做独立基础审查。没有把源码比对或这个复算脚本替作内核验证。

## 附录　独立复算

在含上述对象的 Git 仓库内，以启用断言的 Python 3.10 或更高版本运行下列代码。只读 Git 对象，只用标准库。读取的是原始 JSON、已审计的移植数表及三图采样点，不导入作者的 `verify.py`、`classify.py` 或 Lean 生成脚本。脚本复算数值和有限计数，连续参数与拓扑结论的依据见正文。本次直接从本文代码块提取脚本，在 Python 3.12.14 下重新运行，全部断言通过。

<details>
<summary>展开 Python 复算代码</summary>
```python
from fractions import Fraction
from itertools import product, combinations_with_replacement
from collections import Counter
from random import Random
import hashlib, json, re, subprocess

def blob(oid):
    return subprocess.check_output(["git", "cat-file", "blob", oid])

def det(t, p=101):
    m = [row[:] for row in t]
    d = 1
    for i in range(len(m)):
        j = next((k for k in range(i, len(m)) if m[k][i] % p), None)
        if j is None:
            return 0
        if j != i:
            m[i], m[j] = m[j], m[i]
            d = -d
        d = d * m[i][i] % p
        for k in range(i+1, len(m)):
            a = m[k][i] * pow(m[i][i], -1, p) % p
            m[k] = [(x-a*y) % p for x, y in zip(m[k], m[i])]
    return d

raw = blob("1613c4ac62085ab56f750c0c8303f383f4657c8b")
assert hashlib.sha256(raw).hexdigest() == "8ac96271d7e413a2aae533a6b19cb980eeb8cdea937875a95dc9d1efccc2bb64"
cert = json.loads(raw)
assert [cert[k] for k in ("degree", "precision_bits", "radius_bits", "target_radius_bits")] == [30,48,31,56]
assert cert["left_right"] == [[1,1],[2,2],[3,3],[2,4],[5,5],[5,6]]
n, D, r, eta = 31, 2**80, 2**49, 2**24
cols = cert["index"]
assert len(cols) == n and sorted(set(range(35))-set(cols)) == [3,15,16,19]
A = [v*2**32 for v in cert["center"]]
R = [[v*2**32 for v in row] for row in cert["preconditioner"]]
assert len(A) == 35 and len(R) == n and all(len(row)==n for row in R)
assert (det(cert["preconditioner"]), det(R), det(R)*pow(D,-n,101)%101) == (99,86,90)
src = blob("4c7dfdaa5260d5bfd3e786fdf17f334d7aed15cb").decode()
table = {k:s.split(",") for k,s in re.findall(r"^def (\w+) .*? := !\[(.*)\]$",src,re.M)}
def vec(k):
    return list(map(int,table[k]))
def matrix(k):
    assert table[k] == [k+str(i) for i in range(n)]
    return [vec(j) for j in table[k]]
assert vec("centerRaw") == A and matrix("rnum") == R
assert table["slot"] == ["some "+str(cols.index(k)) if k in cols else "none" for k in range(35)]

# 每个系数同时存中心、全立方取值和 31 个两点割线区间。
z, one = (0,0), (D,D)
def add(a,b):
    return a[0]+b[0], a[1]+b[1]
def neg(a):
    return -a[1], -a[0]
def mul(a,b):
    p = [i*j for i in a for j in b]
    return min(p)//D, (max(p)+D-1)//D
def bound(a):
    return max(abs(a[0]),abs(a[1]))
def const(v):
    return [(v,v),(v,v)] + [z]*n
def param(k):
    a = const(A[k])
    if k in cols:
        a[1] = A[k]-r, A[k]+r
        a[2+cols.index(k)] = one
    return a
def plus(a,b):
    return list(map(add,a,b))
def times(a,b):
    return [mul(a[0],b[0]),mul(a[1],b[1])] + [
        add(mul(i,b[1]),mul(a[1],j)) for i,j in zip(a[2:],b[2:])]

# 用同一个无截断卷积器分别做区间复算和有理数端点检查。
def chart(weights,zero,unit,add_,mul_):
    qs = [[unit],[zero,unit]]
    it = iter(weights)
    def mix(a,b):
        out = qs[b][:] if a else [zero]*len(qs[-1])
        for h in range(a,b):
            v = next(it)
            for k,t in enumerate(qs[h]):
                out[k] = add_(out[k],mul_(v,t))
        return out
    for i,j in cert["left_right"]:
        x,y = mix(1,i),mix(1,j)
        q = [zero]*(len(x)+len(y)-1)
        for h,a in enumerate(x):
            for k,b in enumerate(y):
                q[h+k] = add_(q[h+k],mul_(a,b))
        qs.append(q)
    out = mix(0,8)
    assert next(it,None) is None and [len(q)-1 for q in qs] == [0,1,2,4,8,10,20,30]
    return out

result = chart(map(param,range(35)),const(0),const(D),plus,times)
fc, J = [row[0] for row in result], [row[2:] for row in result]
assert fc == list(zip(vec("fcLo"),vec("fcHi")))
for k,name in enumerate(("jl","ju")):
    assert [[v[k] for v in row] for row in J] == matrix(name)
def dot(row,v):
    ans = z
    for a,b in zip(row,v):
        ans = add(ans,mul((a,a),b))
    return ans
delta = fc[:]
delta[-1] = add(delta[-1],neg(one))
E = [bound(dot(row,delta)) for row in R]
U = [sum(map(abs,row)) for row in R]
L = [sum(bound(add(neg(dot(row,col)),one if i==k else z))
         for k,col in enumerate(zip(*J))) for i,row in enumerate(R)]
e,u,l = map(max,(E,U,L))
assert (e,u,l) == (3066595643,167016826351374710297591808,150535536026752455641)
assert (E.index(e),U.index(u),L.index(l)) == (29,27,9)
h = Fraction(e*D + u*eta + l*r,D)
assert h == Fraction(162098489328216396249,2147483648)
assert l < D and -(-h//1) == 75482991212 < r
def rational(a):
    return chart(map(lambda t:Fraction(t,D),a),0,1,lambda x,y:x+y,lambda x,y:x*y)
exact = rational(A)
assert all(lo<=v*D<=hi for (lo,hi),v in zip(fc,exact))
exact[-1] -= 1
assert all(abs(sum(a*b for a,b in zip(row,exact))) <= w for row,w in zip(R,E))
for j,k in enumerate(cols):
    a,b = A[:],A[:]
    a[k] += r
    b[k] -= r
    for row,f,g in zip(J,rational(a),rational(b)):
        lo,hi = row[j]
        assert lo <= (f-g)*D**2/(2*r) <= hi
print("30 次证书通过", e,u,l,-(-h//1))

# 常数对在将来只能触发常数分支，故不把它们写入历史。
for ordered,expected in [(True,53716),(False,5274)]:
    states = {(frozenset((0,1)),frozenset())}
    for turn in range(6):
        nxt = set()
        for s,hist in states:
            for i,j in product(s,repeat=2):
                if not ordered and i>j:
                    continue
                if i*j==0:
                    nxt.add((s,hist))
                    continue
                if (i,j) in hist:
                    prev = lambda a:max(t for t in s if t<a)
                    more = range(1+max(prev(i)+j,i+prev(j)))
                elif i+j in s:
                    more = range(i+j+1)
                else:
                    more = [i+j]
                nxt.add((s.union(more),hist|{(i,j)}))
        states = nxt
    assert len(states)==expected
    assert set().union(*(s for s,_ in states)) == set(range(29)) | {30,32,33,34,36,40,48,64}
print("次数覆盖通过")

def walk(ds=(0,1),gates=()):
    if len(gates)==6:
        yield ds,gates
        return
    for i,j in combinations_with_replacement(range(1,len(ds)),2):
        d = ds[i]+ds[j]
        if d>ds[-1]:
            yield from walk(ds+(d,),gates+((i,j),))

tree = list(walk())
assert len(tree)==2214
limits, high, finals = Counter(),Counter(),[]
for ds,gs in tree:
    if ds[-1]>32:
        rawcount = 8+sum(i+j-2 for i,j in gs)
        assert rawcount < ds[-1]+1
        high[ds[-1],rawcount] += 1
    if ds[-1]!=32:
        continue
    count,level = 8,[1]*5
    for t,(i,j) in enumerate(gs,2):
        old = ds[:t]
        M = max([ds[i]+ds[h] for h in range(1,j)] +
                [ds[j]+ds[h] for h in range(1,i)],default=-1)
        k = min(i+j-2,len(set(range(M+1))-set(old)))
        if old==(0,1,2,4,6) and i==j==4:
            k = min(k,5)
        count += k
        if t>=5:
            level.append(max(level[:i+1])+max(level[:j+1]))
    if ds[:5]==(0,1,2,4,8) and max(level)<=4:
        count = min(count,32)
    limits[count] += 1
    if count>=33:
        finals.append(gs)
assert limits == {28:2,30:4,31:3,32:8,33:3}
assert high == {(33,33):2,(34,34):4,(36,35):6,(36,36):6,(40,36):8,(48,37):5,(64,38):1}
prefix = ((1,1),(2,2),(3,3),(3,4))
assert finals == [prefix+tail for tail in (((3,5),(6,6)),((4,5),(5,6)),((5,5),(4,6)))]
print("高次路径", sorted(high.items()),"32 次路径", sorted(limits.items()))

# 独立有限差分。列 29、30 固定，其他 33 列各只动一次。
rng = Random(1)
pt = [rng.randrange(1,101) for _ in range(35)]
model = blob("7ddb33bd044b16464444e1857b785a5f7d6fae89").decode()
assert pt==list(map(int,re.search(r"def origin .*?!\[([\d,]+)\]",model,re.S).group(1).split(",")))
p = 101
def evaluate(v,x,gs):
    vals,it = [1,x],iter(v)
    def factor(i):
        return (vals[i]+sum(next(it)*a for a in vals[1:i])) % (p*p)
    for i,j in gs:
        vals.append(factor(i)*factor(j) % (p*p))
    out = sum(next(it)*a for a in vals) % (p*p)
    assert next(it,None) is None
    return out
vd = det([[pow(i,j,p) for j in range(33)] for i in range(33)])
assert vd == 87
for gs,want in zip(finals,[48,30,59]):
    jac = []
    for i in range(33):
        f = evaluate(pt,i,gs)
        row = []
        for k in range(35):
            if k in (29,30):
                continue
            v = pt[:]
            v[k] += p
            a = (evaluate(v,i,gs)-f) % (p*p)
            assert a%p==0
            row.append(a//p)
        jac.append(row)
    assert det(jac)*pow(vd,-1,p)%p == want
    print("采样子式、系数子式",det(jac),want)
```

</details>
