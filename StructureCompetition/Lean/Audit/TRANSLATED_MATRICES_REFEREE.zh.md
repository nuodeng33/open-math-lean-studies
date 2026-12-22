# 第十章 大平移后近似正定矩阵的共同支撑独立审查

**第三关通过。** 固定研究树 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `StructureCompetition/TRANSLATED-MATRICES.md` 摘要为 `2540275308a4b54452a24c9965f23c8840dce66a3a747c3e21178327f178dac4`。复核 30 个 `TranslatedMatrices` 模块至 `Sharper`。有限和的三个结论、秩一共同射线及严格阈值反例、有限正测度的几乎处处版和单矩阵最低主元修正均有对应证明。未发现将原矩阵半正定当成输入、统一有限和各项常数、遗漏退化维数或把几乎处处提升到处处的情形。

## 对象与假设

取 \(n=N+1\)。`Vec n` 的坐标按 \(0,\ldots,N\) 升序，矩阵行 \(j\)、列 \(i\) 的平移项为 \(\binom ij t^{i-j}\)。\(i<j\) 时二项式系数为零，消除自然数截断减法的影响。`actual_move` 用 Taylor 系数，`translated_high` 处理 \(j\ge n\) 的项。`polynomial_translate` 给整个多项式的等式 \(p(X+t)\)。`shift` 为 \(TAT^{\mathsf t}\)，故测试原矩阵时向量变为 \(T^{\mathsf t}x\)。

`Lower A κ` 对每个矩阵有自己的 \(C\ge0\) 和最终成立时间，所有测试向量共享该时间。`lower_iff` 在实对称假设下严格等价于 \(TAT^{\mathsf t}+(C/t^\kappa)I\succeq0\)。\(t\to+\infty\) 保证后续实幂变形只需在正数上做。有限和用 `Lower.add` 合并两个常数和两个最终条件，因而先对每一项各自量化即可。

## 单矩阵与最低主元

`Leading, Columns, Annihilator` 以首一且更高位全零定义主元次数。非零向量的最高非零位必为主元。按主元坐标读取在 \(W\) 上单射，逆序补足每个坐标得满射。于是主元恰有 \(k=\dim W\) 个，`column` 是在主元处取单位列的基。令 \(\Pi\) 为该基上的插值。`row W i` 作用在向量上为 \(x_i-(\Pi x)_i\)，主元位置给零，全部行张成 \(W^\perp\)。

`Pascal, Lifts, Stretch, Normalized, System, RightInverse` 以有限行 \((\binom ij)_i\) 为多项式测试函数。乘 \(i-a\) 只需额外一阶，故有限根集的连乘和主元基数插值函数都在预期次数内。对 \(p\) 定义 \((S_t p)_i=t^i p_i\)。若 \(p\) 的次数至多 \(s\)，则 \(S_t p=t^s T(t)^{\mathsf t}v(t)\)，其中 \(v(t)\) 有有限极限。这个表示就是 `Lift s`，允许“对所有充分大的 \(t\)”成立。主元 \(i\) 所对应的首一列为 \(c_i\)，有
\[
 t^{-i}(S_t p)\cdot c_i\longrightarrow p_i .
\]
取次数至多 \(k-1\) 的基数插值函数构造方阵，该归一化系统趋于单位矩阵。行列式最终非零且逆也收敛，因而可精确匹配全部主元测试值。

对秩 \(a>0\) 的矩阵取 \(W=\operatorname{im}A\)。给定 \(u\)，`lift_match` 产生 \(x(t)\) 满足 `Lift (a-1)` 且 \(x(t)-u\in W^\perp\)。对称性使 \(Q_A(x(t))=Q_A(u)\)。`Lower.test` 的误差为 \(O(t^{2(a-1)-\kappa})\)，严格负指数给半正定性。`extra_match` 对主元共同下界 \(r\) 进一步使用右端 \(t^{r-i}(u\cdot c_i)\)，\(i=r\) 时极限仍能保留。现在 \(t^{-r}x(t)\) 与 \(u\) 在 \(W\) 上一致。误差衰减条件是
\[
 2(a-1)<\kappa+2r .
\]
`positive_refined` 因而允许 \(r\) 取最小主元。\(r>a-1\) 时仍保留完整收益，指数并未在零处截断。秩零情形另由 `zero_rank` 处理。

## 最高总次数检测及共同支撑

设 \(A+B\) 的像为 \(W\)。在 \(W^\perp\) 上两项的二次型和恒零，同时应用近似下界得到夹逼。对两条 `Lift k` 且最终落在 \(W^\perp\) 的向量，\(\kappa>2k\) 时 `mixed_zero` 通过极化令 \(A\) 的混合值趋于零。此处 \(B\) 是其他项的和，既不要求单项共用一个下界，也不要求 \(A+B\) 预先为半正定。

`Polar, Highest, Entry, Last, Mixed` 中的辅助块为 \(H_{ij}=\mathrm{row}_i^{\mathsf t}A\,\mathrm{row}_j\)。若限制非零，取一项 \(H_{ij}\ne0\) 使 \(h=i+j\) 最大。两索引都不在主元集 \(D\)。左侧测试多项式取 \(\prod_{a\in D}(X-a)\)，右侧以 \(D\cup(\{0,\ldots,\min(h,N)\}\setminus\{j\})\) 为根集，次数分别至多 \(k,k+h\)。第二个根集按集合并去重，故右侧在 \(j\) 非零，能直接消去同反对角线其他列。`lift_vanishing` 用收敛到零的插值修正得到最终精确垂直的向量。右侧整体再除以 \(t^h\)，两边均只需 `Lift k`。

双线性值逐项含 \(t^{a+b-h}\)。高于 \(h\) 的块恒零，低于 \(h\) 的项衰减，等于 \(h\) 时仅 \((i,j)\) 留下非零极限，与混合值极限矛盾。这个插值法只需收敛，不要求对修正再给统一 \(O(t^{-1})\) 常数。它也覆盖 \(W=\{0\}\) 和满秩情形。由双线性消失，\(A(W^\perp)\subseteq W\)，其余方向由 \(k\) 个主元坐标轴补足，故 \(\operatorname{rank} A\le2k\)。

`Common, Mixture, Ray` 对有限指标集逐项去掉当前项再加回。\(k=0\) 时只需 \(\kappa>0\)，秩界迫使所有项为零。\(k\ge1,\ \kappa>4k-2\) 同时足以应用双线性消失与单矩阵正性。半正定矩阵在零二次型向量上作用为零，故各项的像在 \(W\) 中。\(k=1,\ \kappa>2\) 时可在所有项之前固定同一个非零列 \(v\)，每项等于 \(c_i vv^{\mathsf t},\ c_i\ge0\)。`Endpoint` 的 \(\operatorname{diag}(-1,1)\) 和 \(\operatorname{diag}(1,0)\) 满足 \(\kappa=2\)，和秩一而首项不定。`Rayleigh.lean` 中的 `Endpoint.exact_min` 以平方差和达到等号的单位向量证明最小 Rayleigh 商为 \((t^2-\sqrt{t^4+4})/2\)，`Endpoint.least_asymptotic` 给乘 \(t^2\) 后趋于 \(-1\)。因此严格阈值不能改为闭端点。

## 有限正测度

`Entries` 要求每个矩阵元可积。`Uniform` 要求某个可积的几乎处处非负 \(C(\omega)\)，存在共同 \(t_0\)，对几乎所有 \(\omega\) 及全部 \(t\ge t_0\)、全部向量满足下界。限制到任意可测子集和补集后二者仍成立。通过 `aggregate_pair` 把有限求和与积分交换，得到部分积分的近似下界，常数为对应的 \(C\) 积分。两个部分积分之和是总体，故每个部分都满足共同支撑结论。

`ae_vanishes` 对有限对湮灭行逐项利用全部可测集上的积分为零。`ae_psd` 对可数稠密向量列逐项利用全部可测集上的积分非负，再以二次型连续性推广，避免不可数多个零测集取并。`integral_mixture` 在同一几乎处处集合上组装三个结论。`integral_rank_one` 把共同向量的存在放在几乎处处量词外。未把该结论外推到缺少可积常数或起始时间不统一的族，亦未推出支撑内两个方向的具体计算必须相同。

## 私有核验

复算仅含文件名、按文件名排序的 `sha256sum` 清单摘要 `451d3c788ab3d6ee60bbea62accf6ff87ad42cd8ce8d7cb0db98fa1af90a768b`，以 `StructureCompetition/` 起算的清单摘要 `ef59cc5246f633edfdf21e332c1359eee45a6e952b5ce788e486cb9abdccd908`。30 源构成完整项目闭包，私有目录从空项目对象重编译并逐一比对工作树。Lean 4.37.1，单线程、`--trust=0`、警告即错、两项禁自动隐式参数。157 条具名证明均只依赖 `propext`、`Classical.choice`、`Quot.sound`。全部 248 个声明含 202 个定理常量，244 个声明用三项标准公理，4 个仅用 `propext`。

另用外部 Lean 文件直接从大平移后加标量单位矩阵为半正定的假设，重述有限和、最低非零像多项式次数修正、有限测度共同起点的三个应用。有限和结论显式展开到所有向量的配对及像的存在见证。三条均通过严格编译和三项标准公理检查。该文件摘要为 `298d6cfa0295b1ebf99d9af3870d3171420d1a02b5d755570066d50c3ef17ea3`。本次按第三关计，未另计盲审和内核重放。
