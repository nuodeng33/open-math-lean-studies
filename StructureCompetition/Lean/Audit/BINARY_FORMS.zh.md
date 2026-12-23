# 第九章实对称二元型证明记录

研究稿取 `084c682fdabdd61b3dacb44b6bfecb195a22f322:StructureCompetition/BINARY-FORMS.md` 及 `BINARY-CLASSIFICATION.md`，命名空间 `StructureCompetition.BinaryForms`。本包在实二元齐次系数空间允许任意同次微扰，与全张量模型分开。

## 第一批 10 个模块

`Core, Bombieri, Powers, Circle, Spectral, Local, Normalize, Adjacent, ProductGap, Determinant`，入口 `StructureCompetition.BinaryForms.Determinant`。按文件名排序，逐行取 SHA-256、两个空格、文件名及 LF 后，清单 SHA-256 为 `d3527a32eb63161fa29735e00a3693650e1384d1b20a1e6cdec03abf8984217d`。固定 Lean 4.37.1 与 mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，以 `--trust=0` 配合警告视为错误、禁用两种自动隐式参数逐源构建。10 次编译无诊断，95 项 `#print axioms` 均在三标准公理子集内，单线程独立 `leanchecker -v` 逐模块 10 次均通过。

**空间与范数。** `Form d P` 对一元多项式要求自然次数至多 \(d\)，将第 \(j\) 项系数解释为 \(x^{d-j}y^j\) 的系数。一元次数不足 \(d\) 时保留垂直射影点，`hom_vertical`、`hom_affine` 分别给出实际取值。`period` 为 \((-\pi/2,\pi/2]\)，恰好保留一个垂直代表。`energy_eq` 给原始 Bombieri 平方范数，`pair_atom`、`projection_nearest` 给纯幂再现及对称秩一锥上的最近点与距离公式。`normalize_iff` 证明非零点的比值局部极小等价于谱归一化后的谱球内平方范数局部极大。邻域用平方 Bombieri 距离小于正实数定义。

**两条严格不等式。** 原稿用复高斯矩。本包另从系数算术证明。取 \(D\ne0\)，一元次数至多 \(d-2\)，写 \(X\) 为 \(y/x\) 的仿射坐标。记 \(w_i=\binom di\)，\(b_i=[X^i](XD)\)。对 \(i+2\le d\)，有 \(w_iw_{i+2}<w_{i+1}^2\)，故
\[
 2b_i b_{i+2}/w_{i+1}\le b_i^2/w_i + b_{i+2}^2/w_{i+2}
\]
并在 \(b_i\ne0\) 时严格。最高端的单独一项由 \(D\) 的次数界处理，严格见证取 \(i=1+\deg D\)。相加得 `product_gap` 即 \(\|xyD\|_B^2-\langle x^2D,y^2D\rangle_B>0\)。`determinant_identity` 进一步证明对任意两个实线性型 \(A=ax+by,\ B=cx+ey\)，
\[
 \|ABD\|_B^2-\langle A^2D,B^2D\rangle_B
 =(ae-bc)^2(\|xyD\|_B^2-\langle x^2D,y^2D\rangle_B).
\]
`independent_gap`、`nonreal_gap` 因此覆盖线性型独立时原稿重根与非实根论证所用的两条严格能量比较。这一批尚未把比较回接到可行的二阶扰动，也未据此宣称临界根或分类主定理。

## 第二批 12 个模块

`Rotor, Angular, Projective, Interpolate, Taylor, Compact, Compare, Trial, Variation, Coupled, ExcludePair, RealRoots`。入口 `StructureCompetition.BinaryForms.RealRoots`。累计 22 份源文件的上述清单 SHA-256 为 `9fdc7f7cd5a41e67e5870a1aedd62765a73b62e0c29efc2124d5d7f1a8a3f394`，22 次逐源编译、153 条具名公理核查及 22 次逐模块重放均通过。

**§1 变分与计数。** `rotor` 是角导数在仿射坐标中的表达式 \((1+X^2)P'-dXP\)。`trace_derivative` 先在余弦非零处计算，再用导数连续性证明包含垂直方向的一致公式。`skew_identity` 由相邻二项式递推实现旋转的反对称内积恒等式。`direction_count` 计入垂直方向，当第 \(d\) 个系数为零时，其余仿射根至多 \(d-1\) 个。`contact_count` 由极值点驻定性给出非恒定时的接触数上界。`interpolate` 对至多 \(d+1\) 个射影代表证明齐次插值，包括垂直点。

两次中值定理给出 `trace_taylor`。对每个正步长 \(h\)、角度 \(x\) 和可正可负的速度 \(a\)，某个 \(u\in(0,h)\) 使
\[
 P(x+ha)=P(x)+haG(x)+h^2a^2P''(x+ua)/2.
\]
在 `RotationAt` 中只需速度在给定接触点连续。若 \(Q=aG\) 于该点附近成立，且 \(H=a^2P''/2\) 在该点取值正确，则连续性和上述公式给任意 \(\varepsilon>0\) 的邻域谱估计 \(1+\varepsilon h^2\)。也允许在某些接触点直接有 `InwardAt` 的一侧内向条件。用紧区间及端点的反足关系取得所有方向共用的一段步长。`LocalMaximum.first` 对任意在接触集消失的同次 \(Q\) 给 \(\langle P,Q\rangle_B=0\)。`LocalMaximum.second` 使用平方能量的精确展开与径向归一化给出原稿 (1)。

**§2 非实根。** `LocalMaximum.coupled` 对两个互补角速度只插值一个二次校正，另一个取 \(P''/2-H\)。若 \(G=(A^2+B^2)D\)，\(A,B\) 独立，则两速度分别取 \((A^2-B^2)/(A^2+B^2)\)、\(2AB/(A^2+B^2)\)。两条二阶不等式相加后与第一批的 `nonreal_gap` 矛盾。`LocalMaximum.all_real` 对 \(d\ge2\) 非恒定谱球局部极大点排除所有非实仿射根，`LocalMaximum.real_split` 给出 \(\mathbb R[X]\) 上分裂。垂直方向本来就是真实方向，其重数不由本批单独限定。

## 第三批 8 个模块

`MeanSign, Crossing, Flat, Quotient, Square, Critical, Double, RootLaw`。入口 `StructureCompetition.BinaryForms.RootLaw`。累计 30 份文件的清单 SHA-256 为 `78acf05fd3f9567e23527d7396520651784cdb1d2733387d670699bd215167cb`。30 次严格逐源编译、185 条具名公理核查及 30 次逐模块重放全部通过。

**原稿定理。** `binary_forms` 对每个 \(d\ge3\) 的实二元齐次型，只假设在谱球上局部极大化平方 Bombieri 范数、圆周上不恒定。结论包含谱归一化、实分裂、恰 \(d\) 个不同的实射影临界根、任意实角的一阶导为零时二阶导非零，以及接触数 \(k\) 满足 \((d+2)\mathbin{\mathrm{div}}2\le k\le d\)。左端正是 \(\lceil(d+1)/2\rceil\)。`binary_ratio` 是谱归一化的局部比值极小版本。非退化性对所有临界方向有效，包括非接触方向。

**§3 的平坦接触。** 若 \(G=B^2D\)，取实线性型 \(A=B'\)，令 \(Q=ABD,\ V=A^2D,\ H=V'/2\)。此处撇号均为角导数。非零线性型 \(B\) 与其角导数必独立。对于 \(B(s)\ne0\) 的接触，角速度 \(\alpha=A/B\) 可微，\(Q=\alpha G,\ V=\alpha^2G\) 给所需的两阶比较。

在 \(B(s)=0\) 的接触，无需预设任何重数上限。若 \(f'\) 实解析，则对所有足够近的 \(x\)，某个 \(c_x>0\) 满足
\[
 f(x)-f(s)=c_x(x-s)f'(x).
\]
`slope_sign` 从实解析零点的孤立性及中值定理得到此式。导数在邻域恒零的情形也包括在内。记 \(\sigma=P(s)\)，则 \((x-s)\sigma G(x)\le0\)。把同一结论用于 \(B\)，得 \(B(x)=c_x(x-s)A(x)\)。于是 \(G=c_x(x-s)Q,\ Q=c_x(x-s)V\)，推出 \(\sigma Q\le0,\ (x-s)\sigma V\le0\)。连续性迫使 \(V(s)=0\)，再由上述中值论证给 \(\sigma V'\le0\)。两项在同一固定邻域内弱内向。`LocalMaximum.double_variation` 用一阶消失和二阶不等式推出 \(\|Q\|_B^2\le\langle G,V\rangle_B\)，与严格比较矛盾。仿射重复根对应 \((X-a)^2\)，垂直重复根对应仿射次数至多 \(d-2\) 时的 \(x^2\) 因子，均已排除。

**§4 接触下界。** 若 \(2k\le d\)，取全部接触直线方程之积的平方，按需再乘 \(x^{d-2k}\)。所得 \(Q\ne0\)，在各接触取值及角导数均为零。取 \(Q\) 与 \(G\) 的连续延拓差商之比为角速度。由于临界根均简单，分母在对应接触非零，角速度在该点为零，二次校正可取零。二阶不等式将迫使 \(\|Q\|_B^2\le0\)，矛盾。

## 第四批 8 个模块

`Radial, Grid, Moment, Quadrature, Basis, RadialMax, Harmonic, HarmonicNorm`，入口 `StructureCompetition.BinaryForms.HarmonicNorm`。累计 38 份文件的清单 SHA-256 为 `8131cdde1cd9ac663a135a7335b62522183a6abcee256af24b48395694ee81fb`。本批严格逐源编译 8 次，60 项具名证明公理检查、8 次逐模块重放均通过，累计 245 条具名证明。

**BINARY-FORMS §4 径向例外。** 设 \(d=2n\)，取 \(N>d\) 个等角射影方向。\(N\) 条单位线性型的 \(2n\) 次幂之和在这 \(N\) 点取同一值 \(M\)，由射影根数界推出其恒等于 \(M I\)，其中 \(I=(x^2+y^2)^n\)。比较常数项和二次项求出 \(M=N\binom{2n}{n}/2^{2n}\)。`radial_pair` 和 `radial_energy` 给出精确有限求积与 \(\|I\|_B^2=2^{2n}/\binom{2n}n\)。

取 \(N=d+1\)，以 \(B_s\) 为各点的插值基。对谱球内的 \(I-H\)，各点 \(H(s)\ge0\)。`finite_bound` 以系数空间的柯西不等式控制有限个 \(\langle B_s,H\rangle_B\)。当 \(H\) 的范数充分小时，
\[
  \|H\|_B^2 = \sum_s H(s)\langle B_s,H\rangle_B
       \le M^{-1}\sum_s H(s)=\langle I,H\rangle_B .
\]
只要 \(H\ne0\) 就有 \(\|I-H\|_B^2<\|I\|_B^2\)。由此得到严格局部极大。任意谱球局部极大必有谱范数一，见 `LocalMaximum.unit`。由反足奇偶性和同次插值，`constant_maximum` 穷尽所有圆周恒定的局部极大点。

**顶频谐波。** `wave d a` 是 \(\Re(e^{ia}(x+iy)^d)\)，其圆周值为 \(\cos(a+dt)\)。`wave_pair` 以二项式交错和算出任意两个相位的内积。对 \(d>0\)，`wave_spectral` 给谱范数一，`wave_energy` 给平方 Bombieri 范数 \(2^{d-1}\)，`wave_contacts` 刻画全部接触角。`radial_exception` 由此证明每个偶数 \(d\ge4\) 的两个径向型都严格局部极大且非全局极大。本批未使用谐波全局最优性作前提，也未在本批证明其全局最优。

## 第五批 12 个模块

`OneSided, Support, Represent, Balance, Stationary, TwoAxes, SmallSupport, Segment, AxesExclude, CubicAxis, CubicPath, CubicExclude`，入口 `StructureCompetition.BinaryForms.CubicExclude`。累计 50 源的清单 SHA-256 为 `f3b99fec30ad3217b7aa0553a7e1ba52f41285d35bde7720bea4a44815bb1362`。本批 12 次严格编译、84 项具名公理检查、12 次单模块加锁重放均通过，累计 329 条具名证明。

**BINARY-BALANCE (1)、§2、§5，BINARY-CLASSIFICATION §1。** `Support` 记录谱归一化、有限互异射影代表、正权、接触条件和有符号纯幂分解，允许有未列出的接触。`LocalMaximum.weak` 对每个弱内向的同次方向推出配对非正，证明时先扣除任意小的正倍原型得到严格内向。对非常定型，取全部接触点的有符号基数插值型 \(B_s\)，使其在 \(s\) 处等于原型的接触符号，在其他接触点为零。负的插值方向弱内向，因此 \(w_s=\langle P,B_s\rangle_B\ge0\)。任意同次型减去其接触插值后与原型正交，故这些权给出所需表示，滤去零权即可。圆周恒定的情形用上一批的等角网格分解。`LocalMaximum.balanced` 与 `LocalMinimum.balanced` 对谱球局部极大及任意非零比值局部极小的谱归一化都给出平衡。`Support.mass` 给总权等于平方范数。`Support.unique` 在非常定情形用同一组插值型读回权，证明支集和其上正权唯一。

**一、二条支撑线。** `Support.single`、`Support.double` 分别得到权一的单轴纯幂和正交双轴有符号和。正交性由第一支撑线上的角驻定和射影代表的正弦差非零推出。`axis_support`、`axes_support` 给反向构造。\(d\ge3\) 时，`Support.small_all` 证明接触集正是所列支集，平方谱比依次为一与二分之一。`axis_not_maximal` 用正交纯幂作双侧扰动，`two_not_maximal` 对 \(d\ge4\) 用 \(\ell_s^{d-2}\ell_t^2\) 作双侧扰动。

**BINARY-CLASSIFICATION §5 的三次改进。** 令 \(P=a\ell_s^3+b\ell_t^3\)，其中 \(a,b=\pm1\)，两轴正交。记 \(A=a\ell_s+b\ell_t\)，取
\[
 Q_r=rP+\frac{r-r^3}{2}A^3.
\]
圆周上 \(Q_r=(3rA-(rA)^3)/2\)，故 \(r^2\le2\) 时可行。其平方范数为 \(2+2(r^2-1)^3\)，与 \(P\) 的平方距离为 \(2(r-1)^2(r^4+2r^3-r+1)\)。`cubic_improvement` 取 \(r=1+\delta/16\)，对每个 \(0<\delta\le1\) 给范数距离不超过 \(\delta\)、平方范数增加至少 \(\delta^3/256\) 的可行型。`Support.large` 因而对所有 \(d\ge3\) 的局部极大点排除一、二线支集。上述具体改进量仍需与任意对称三次微扰的改善上界分开。三线以上的平衡分类、谐波全局性和其余比值局部速率均未由本批给出。

## 第六批 19 个模块

`Multiplicity, RootMass, Sweep, Gaps, Rolle, Directional, Definiteness, Changes, Cuts, Parity, SignLaw` 与 `Lift, ExtraRoot, Omitted, Neighbors, AdjacentSigns, Patterns, EqualSigns, SignChoices`。入口 `StructureCompetition.BinaryForms.SignChoices`。累计 69 份源清单 SHA-256 为 `876e1532c0e709e89c76be766f3e19c61879f434f6d3d7128197d0eee1456c57`。两组各自通过严格逐源编译、具名公理检查与逐模块加锁重放。新增具名证明分别为 55 和 38，累计 422。

**BINARY-BALANCE §§1–2 与 BINARY-CLASSIFICATION §3。** `Vanishes f t n` 要求从函数值开始连续 \(n\) 阶为零，`RootMass f n` 要求某一半开射影周期中的有限见证重数和至少 \(n\)。借反足变换将见证移到任意半周期。沿 \((-\sin q,\cos q)\) 的方向导数在角坐标中为
\[
 d\sin(t-q) f(t)+\cos(t-q) f'(t).
\]
在 \(q\pm\pi/2\) 所在直线上保留全部重数，其他见证点各至多损失一重。把前一条直线取作周期端点，内点中每个相邻开区间用 \(f(t)/\cos^d(t-q)\) 的 Rolle 定理补回一根。`RootMass.sweep` 得出总损失不超过一。\(\texttt{RootMass.degree}\) 用不使方向导数恒零的方向归纳，给出含重数的次数上界。

`sign_variation` 与 `sign_variation_of_order` 对至少两条互异支撑线、系数非零且合成型非零的实幂和给出循环符号变差上界。选择内部每个变号间隙的一点，必要时在首尾之间再取一点。变号次数与总次数之差为偶数时，逐次求导后所有剩余系数同号，且剩余次数为偶数。至少两条不同实直线保证没有共同实零点。符号变差不小于次数时直接用次数上界。整个论证包括无穷远方向、跨周期末端的符号约定以及任意有限角重数。

**平衡的符号分类。** `Lift.shift` 同时移动支集和权值。以所选支撑线作为周期终点，沿其垂线的导数消去该项。余下各支撑线上导数值与对应新系数同号，在终点却有一根。`forced_closing` 将该额外根与内部每个变号间隙的根相加，迫使循环首尾之间还须有变号。`Lift.skip`、`Lift.wrap` 随之推出全部相邻符号乘积相同。\(k\ge3\) 时 `Support.alternatives` 给两种可能。同号型要求偶次数且 \(2k\le d\)，交替型要求 \(k\le d\) 且 \(d-k\) 为偶数。同号型的界由与径向型相减后每条支撑线至少二重得到。非常定同号型沿远离同符号径向型的直线可改进，故 `Support.alternating` 对每个非常定局部极大点给出交替支集。任意平衡型的等间距和全接触结论尚需进一步论证。

## 第七批 12 个模块

`Commutator, Annihilator, Remaining, Alternation, Saturation, Constraint, Oscillator, Frequency, CountFrequency, Recognition, Existence, Classification`。入口 `StructureCompetition.BinaryForms.Classification`。累计 81 份源清单 SHA-256 为 `d594d8b915bd3200653e67a5c6749549e552e332ecd036f6de451adab7889edd`，本组 12 次严格编译、59 项具名公理检查和 12 次单模块重放均通过，累计 481 条具名证明。

**BINARY-CLASSIFICATION §4 支集饱和。** 非常定局部极大点的正权支集已知有 \(k\ge3\) 条线，交替符号且 \(d-k\) 为偶数。记 \(G=P'\)，对每条支撑线取一次垂直方向导数。在任意处理到的子集 \(T\) 上，记 \(F_T(t)=\prod_{s\in T}\sin(t-s)\)。`stage_step` 通过交换角导数与方向导数证明中途精确式。所得型是角导数与普通幂和之和，二者系数分别乘上 \(F_T\) 与 \(-F_T'\)，另有公共下降阶乘。取 \(T\) 为全部支集时，前一项消失。在支撑线 \(s\) 上，
\[
 F_T'(s)=\prod_{t\in T,\ t\ne s}\sin(s-t).
\]
`kernel_flip` 证明相邻两项的乘积为负。与原有交替符号相乘后，剩余幂和的系数同号。因此若 \(k<d\)，所得偶次型在实圆周无零点。另一方面 \(G\) 有 \(d\) 个实射影根，逐步应用 `RootMass.sweep` 后仍有至少 \(d-k\) 个根，矛盾。`Support.full` 给 \(k=d\)，`LocalMaximum.all_active` 给所有临界线都接触。

**谐波的必要性。** 选 \(G(t)\ne0\) 的射影代表，令 \(c=(1-P(t)^2)/G(t)^2>0\)。\((x^2+y^2)^d-P^2-cG^2\) 在 \(d\) 条接触线上至少二重消失，又有一个额外零点，故恒零。求导后由非零型只有有限个射影根得到 \(P+cP''=0\)。`oscillator_solution` 以守恒量给出 \(P(x)=P(s)\cos(u(x-s))\)，其中 \(s\) 为任一接触，\(u=1/\sqrt c\)。相邻接触间距至少 \(\pi/u\)，首尾间距计入后推出 \(d\le u\)。若 \(u>d\)，角度 \(s-j\pi/u\)（\(j=0,\ldots,d\)）在同一射影周期内又给出 \(d+1\) 个临界根。故 \(u=d\)。

**局部、全局和比值。** `global_exists` 通过有限插值表示和有界数据的紧性得到谱球平方范数的极大点。`global_iff`、`local_iff` 及 `local_nonglobal_iff` 对所有 \(d\ge3\) 分类。全局极大点恰为相位任意的谐波，余下局部极大点只在偶次出现，为正负径向型。`ratio_classification` 对每个非零实二元型给出经谱归一化后局部比值极小的充要条件。`sharp_ratio` 给
\[
 \mathcal R(P)^2\ge 1/2^{d-1}
\]
并等价刻画等号。未使用维数阈值、已知的谐波最优定理或平衡型等间距分类。这里的分类基于实二元型的对称扰动。所有非极小点的一致阶数陈述、三次退化点的最优速率、纯张量与系数空间之间额外的同构结论需要分别核验。

## 第八批 18 个模块

`Anchors, Cancellation, Difference, CommonSite, Mirror, Symmetry, EqualGaps, Spacing, Sites, Frequencies, Admissible, Sieve, Regular, RegularContacts, GridOrbit, GridWeights, BalanceLaw, Congruence`。入口 `StructureCompetition.BinaryForms.Congruence`。累计 99 份源清单 SHA-256 为 `353fdac080c74807024dcc29e5096bfdc3805f38fbd4bb50ab7ecaee7096edf2`，新增 18 次严格编译、104 项具名公理检查和 18 次单模块重放均通过，累计 585 条具名证明。

**BINARY-BALANCE 定理 1，§§3–4。** `balance_iff` 对每个 \(d\ge3\) 的实二元型双向分类所有谱归一化的平衡，包括非局部极大者。除径向、单轴、双轴情形外，若支集有 \(k\ge3\) 条线，同号要求 \(d\) 为偶数且 \(2k\le d\)，交替要求 \(k\le d\) 且 \(d-k\) 为偶数。实现中相邻符号之比 \(e=1,-1\) 分别对应原稿的指数 \(0,1\)。`Support.complete` 给非常定情形的支集恰为全接触集、权全相同。权唯一性已由第五批证明。

**反射证明。** 原稿通过与等分网格比较排除不等间距。这里先证明单点条件下的唯一性 `Lift.rigid`。把一个支撑位置共同的、符号和权都相同的点放在周期右端。两式作差，在该点相消，并至少二重为零。令 \(V\) 为合并同线项、删去零系数后留下的支集，\(Z\) 为其中差值为零的点。每个 \(Z\) 中的点至少二重，差值非零的点其系数符号与差值相同。内部的变号间隙至多有 \(2|Z|\) 个与 \(Z\) 相接，其余均强制一条不同的内部零线。连同已删去的共同端点，总根数至少为内部变号数加二，超过含首尾比较的变号数。若仅余一条非零系数的线，原始支集还留下至少两条非重合的零线，亦不可能。因而两型相同。

把这个结论应用于原型与其关于任意支撑轴的镜像，`Lift.symmetric` 给出镜面对称，支集唯一性又保证相邻间隙等长。包括跨周期的间隙在内，其总和为 \(\pi\)，故每个间距为 \(\pi/k\)。`Support.agree` 用差型对所有支撑纯幂正交得到等值即相同。

**反向构造和 §6 数值。** 在步长 \(\pi/k\) 的网格上对单位纯幂取相邻系数比 \(e\) 的和，`packet_expansion` 从 \(\cos^d\) 的带符号二项式频率展开和有限几何和保留恰当的频率。`active_modes` 用正权推出接触点上每个保留余弦都达到相同符号。同号时频率 \(0,2k\) 同时出现，交替时频率 \(k\) 出现，故无额外接触。`regular_lift`、`regular_balanced` 证明这些归一化网格都平衡。`Support.point` 给原型的显式相位、整体符号、支集及权。对于 \(e=(-1)^r\)，`critical_residue` 给精确平方谱比
\[
 b=2^{-d}\!\sum_{0\le j\le d,\ d-2j\equiv rk\pmod{2k}}\binom dj ,
 \qquad w_s=(kb)^{-1}.
\]
这里的数值允许不同轨道重复。轨道的实际商计数和核范数等号分类由后续模块单独核对。

## 第九批 11 个模块

`Criticality, ContactCone, Nuclear, Duality, Orbit, Labels, GridLabels, AxisLabels, Codes, ClassLabels, OrbitCount`。入口 `StructureCompetition.BinaryForms.OrbitCount`。累计 110 份源清单 SHA-256 为 `0154810972e8795f67f6025f019abe78d03deab0ca680c4f39b96e411727e6f9`。本批新增 11 次严格编译、56 项具名公理检查和 11 次单模块重放均通过，累计 641 条具名证明。

**一阶条件与对偶等号。** 在谱范数为一的实二元型上，`CriticalPoint` 对每个 Bombieri 正交方向 \(Q\) 要求存在一条接触线使 \(P(s)Q(s)\ge0\)。`critical_iff`、`first_iff` 与 `supporting_iff` 证明这等价于每个弱向内方向的配对非正、谱球上该型支撑自身、具有非负接触分解。证明用向内严格扰动和有限接触集上的插值，径向型另行处理。`nuclear` 定义为谱单位球上配对的上确界，插值紧性给真正最大值。已证范数性质以及对每个非零型的
\[
 \|P\|_B^2\le\|P\|_\sigma\|P\|_*,\qquad
 \text{等号成立}\ \Longleftrightarrow\ P/\|P\|_\sigma\text{ 平衡}.
\]
`critical_cases` 和 `dual_cases` 接到前批四类全表。这里采用具体切向判据及对称谱球对偶范数。

**轨道计数。** `Related` 允许非零实数倍和角坐标 \(t\mapsto \pm t+b\)，涵盖旋转与反射。归一化后该倍数绝对值为一。标签为射影接触数和一个布尔值，后者恰在 \(d\) 偶且全圆取值不变号时为真。无限接触集的 `ncard` 记为 0，归一化保证有限接触集非空。旋转与反射后的半周期代表由显式双射比较。`orbit_label` 证明标签相同当且仅当同轨，`orbit_bijection` 给临界型的实际商集与全标签集间的双射。偶数 \(d=2r\) 的真标签为 \(0,\ldots,r\)，假标签为 \(2,4,\ldots,2r\)。奇数 \(d=2r+1\) 有假标签 \(1,3,\ldots,2r+1\) 和 2。`critical_orbits` 给 \(d\ge3\) 时轨道总数分别为 \(d+1\)、\((d+3)/2\)。此结论不要求各轨道的临界值互异。

## 第十批 10 个模块

`Projection, Closest, Metric, Sphere, Strict, Arrays, Frobenius, TensorNearest, TensorSphere, TensorCases`。入口 `StructureCompetition.BinaryForms.TensorCases`。累计 120 份源清单 SHA-256 为 `22d4c3705fbce77b0defbeb1643c80991c43290d1773801585fca9ddf920f861`。本批新增 10 次严格编译、64 项具名公理检查和 10 次逐模块重放均通过，累计 705 条具名证明。

**BINARY-CLASSIFICATION 的张量结论。** `nearest_iff` 把全部最近纯幂写成谱接触线上的正交投影。射影半周期包括竖直线，两个不同代表之间的余弦绝对值严格小于一，故 \(d>0\) 且原型非零时这些投影各不相同。`unit_distance` 证明球面归一化邻域的距离平方界，`worst_iff` 得到 Frobenius 单位球面上局部最坏与原谱比局部极小的双向等价。径向极小对所有离开正比例射线的充分小扰动严格成立，限制到单位球面时成为通常的严格局部最坏。

用 \(\{1,\ldots,d\}\) 的子集 \(S\) 记录张量下标中取第二个坐标的位置。完整数组有 \(2^d\) 项。`Symmetric` 要求任意位置置换下不变。任意两个等势子集可由置换相连，因此在 \(|S|=j\) 层每个条目均等于 \(c_j/\binom dj\)。`tensor_bijective` 给全体系数与全体对称数组的双射，`tensor_pair` 直接求和得到 Frobenius 配对恰为 Bombieri 配对，`tensor_eval` 给对角取值，`tensor_pure` 给对称秩一锥的双向对应。锥包含零，非零原型的最近点均为非零投影。

`Symmetric.classification` 直接对真实对称数组量化。对 \(d\ge3\)，局部最坏恰为谐波和偶径向两类，全局最坏恰为谐波。距离平方为 \(1-\mathcal R^2\)。`WorstGlobal.nearest` 给 \(1-2^{1-d}\) 和 \(d\) 个最近数组，全部按 \(a+dt\in\pi\mathbb Z\) 的等间隔射影线索引。`WorstLocal.nonglobal` 给 \(d=2n\) 时 \(1-\binom{2n}n/2^{2n}\)，整个射影半周期与最近数组集双射。这里的最优逼近以对称秩一锥为目标，未使用非对称谱范数的 Banach 定理。

## 第十一批 18 个模块

`Rates, EnergyGain, ImprovingRay, Descent, AxisRates, LowestMode, ModeBound, WaveEval, ModeVariation, QuadraticRates, RigidMotion, DiagonalOrbit, CubicEstimate, CubicTests, CubicLimit, DiagonalClass, SharpRates, FixedEnergy`。入口 `StructureCompetition.BinaryForms.FixedEnergy`。累计 138 份源清单 SHA-256 为 `28d8b5445e57117739ecc04e4d9528c03fbdda1fa0c9dbfd7318b232fabfae30`。本批新增 18 次严格编译、70 项具名公理检查和 18 次逐模块重放均通过，累计 775 条具名证明。

**BINARY-CLASSIFICATION 的速率与 BINARY-BALANCE §5。** `Improves d P q` 量化一个依赖于原型的正数 \(c\)，要求对每个充分小的正 \(\delta\) 都存在非零竞争型 \(Q\)，使 \(\|Q-P\|_B\le\delta\) 且 \(\mathcal R(P)-\mathcal R(Q)\ge c\delta^q\)。`quadratic_iff` 在所有 \(d\ge3\) 上证明二阶保证恰好等价于既非局部极小又不属于 \(x^3+y^3\) 的正交缩放轨道。`cubic_exception_iff` 给这个轨道与归一化的带符号正交二轴条件的等价。`exact_cubic` 有同一半径下的存在性下界和对整闭球内任意非零型的上界，阶数均为三。`fixed_energy_iff` 还证明改善见证可以保留原 Bombieri 范数。

* 谱归一化后，以 \(\|Q\|_B^2-\|Q\|_\sigma^2\|P\|_B^2\) 的正增量控制未平方谱比。非临界型有严格向内且与原型正交的直线方向，单轴和高于三次的双轴有双侧可行线段。网格取最低余弦，必要时乘径向因子补齐齐次次数。它在所有接触点上与原型取值一致。两型不同时，沿连接线段的配对一阶项为零，能量有严格二阶增量。
* 剩余的低频单余弦 \(P(t)=\cos k(t-s)\) 取 \(H(t)=\sin k(t-s)\sin((d-k)(t-s))\)。正负基础频率两项的二项式质量已大于 8，故原型能量小于 \(2^{d-1}/4\)。`wave_eval` 以 \(i\) 处的复取值表示与最高谐波的配对，补有径向因子的较低次谐波在该点为零。积化和差给 \(\|H\|_B^2\ge2^{d-1}/4\)。两种符号的扰动都有谱范数平方上界 \(1+t^2\)，至少一种给所需改善。
* 三次下界来自前批显式可行弧。上界直接在对称实三次型上测试。写扰动后多项式为 \(a+3xX+3yX^2+bX^3\)。在 \((1,x)\) 及 \((y,1)\) 取值，计入齐次归一化分母。距 \(1+X^3\) 至多 \(\delta\le1\) 时得到 \(\|Q\|_B^2\le2\|Q\|_\sigma^2+102\delta^3\)。\(\delta\le1/2\) 时未平方谱比降幅至多 \(408\delta^3\)。`Motion` 用任意纯幂展开证明旋转、反射、整体变号保持配对和距离，然后按尺度转移到整个例外轨道。

## 第十二批 13 个模块

`ArcChain, ArcRigidity, ArcUnique, ArcCount, ArcLift, Chebyshev, ChebSites, ChebChain, ChebRigid, FullContacts, ArcComplete, InactiveForm, CodimensionOne`。入口 `StructureCompetition.BinaryForms.CodimensionOne`。累计 151 份源清单 SHA-256 为 `50799d96826e9c0854f76ebdd22769d8e3c28475aef2e1ec743f89ec9894450e`。本批新增 13 次严格编译、44 项具名公理检查和 13 次逐模块重放均通过，累计 819 条具名证明。

**BINARY-CODIM-ONE 命题及 §1。** `one_inactive_iff` 在不要求局部极大或接触平衡的前提下，双向刻画 \(d\ge3\)、谱归一、非常定、有 \(d\) 条不同临界线和 \(d-1\) 条接触线的二元型。恰为
\[
 P(t)=aT_d(b\cos(t-s)),\qquad |a|=1,\quad \cos(\pi/d)<b<1 .
\]
`cheb` 用乘径向因子的齐次三项递推定义，`cheb_cos` 与 `cheb_trace` 证明实际余弦表达。候选在整个参数区间可行。`saturated_harmonic` 对全部有 \(d\) 条接触线的非常定可行型给出最高谐波。

**比较证明。** 把待考察的临界线放在半周期右端 \(s\)。其余 \(d-1\) 条接触线落在开区间 \((s-\pi,s)\)，与端点一起耗尽导数的根数，故相邻接触必交替。两个这样的型若在 \(s\) 处取值相同，且最右内接触符号相同，则差型在 \(s\) 至少二重为零。在先结束的一列交替点后加上另一列的末点。若两列同点结束，选择到右端之间一个差值非零的点，交换两型次序使符号相反。这样得到 \(d\) 个交替符号的测试点。差型在接触测试点取零就至少二重，其他变号间隙均强制内部零点。加上右端两重后，差型的根数至少 \(d+1\)，故两型相同。`ArcChain.rigid` 实现这一唯一性论证。由端点函数值选 \(b\)，并用末个内接触的符号选 \(a\)，与显式候选比较得正规形。全饱和情形取 \(b=1\)。

**局部极大限制。** `balanced_one_inactive` 由网格奇偶条件和支集完备性直接推出有 \(d-1\) 条接触线的非常定平衡型必须为三次双轴。`no_single_inactive` 再用三次可行弧排除。未用所有局部极值均已分类这一结论反推正规形。独立的二次因子恒等式、最高谐波数量界和弧长估计按后续批次分别核验。

## 第十三批 22 个模块

`SecondKind, ChebDerivative, ChebDefect, ChebIdentity, TopAmplitude, BernsteinPhase, BernsteinGrid, Bernstein, SignedModes, ModeEnergy, FourierData, OrthogonalModes, Parseval, Integrated, ModeWeights, TopBound, TopTest, CosineThreshold, TopExclusion, ReflectedSum, RealModes, RealWeights`。入口 `StructureCompetition.BinaryForms.RealWeights`。累计 173 份源清单 SHA-256 为 `69ef0046330a4d34ad66e86bd27565ca96e4278d57de044cbb54490f3c2cc514`。新增 22 次严格编译、85 项具名公理检查和 22 次逐模块重放均通过，累计 904 条具名证明。

**BINARY-CODIM-ONE 式 (1)。** 先由第十二批的独立正规形引入第二类 Chebyshev 齐次型，再对显式余弦求导。令 \(Y\) 为垂直于所选临界线的单位线性型，\(I=x^2+y^2\)。`inactive_identity` 给出次数为 \(d-1\) 的 \(Q\) 及
\[
 G=YQ,\qquad I^d-P^2=Q^2(Y^2/d^2+cI),\qquad c=(1-b^2)/(d^2b^2)>0 .
\]
`cheb_quadratic_positive` 验证二次因子在整个单位圆上为正。这里 \(b\) 是正规形中 Chebyshev 自变量的缩放因子。复点 \(i\) 处取值的递推给 `cheb_amplitude`，最高谐波振幅恰为 \(b^d\)。

**§4 精细 Bernstein 界。** `bernstein` 对每个次数 \(d>0\) 的可行型和每个角度证明 \(P^2+(P'/d)^2\le1\)。若某点违界，选带符号幅值绝对值大于一的最高谐波，使函数值和一阶导数同时吻合。差型在该点至少二重为零，在前一个开半周期有 \(d\) 个严格交替符号的测试点。内部变号强制至少 \(d-1\) 条额外零线，矛盾。此证明不要求临界点简单、已知局部极大或预先满足平衡条件。

**§2 谐波权重与式 (3)、(4)。** `fourier_data` 以任意实纯幂展开构造 \(d+1\) 个共轭对称复系数。分别计算混合型的 Bombieri 配对和角导数。在 \(d+1\) 个等距射影采样点，不同的带符号频率 \(d-2j\) 的差对应非平凡单位根，故离散 Parseval 恒等式精确。将两端共轭项合并，`FourierData.cosines` 给余弦及相位展开。正频率振幅非负，常数项保留符号，权 \(b_j=a_j^2\)，常数项权为 \(2a_j^2\)。`energy_formula` 和 `integrated_real` 给
\[
  \frac{\|P\|_B^2}{2^{d-1}}=\sum_{j=0}^{\lfloor d/2\rfloor}\frac{b_j}{\binom dj},
 \qquad \sum_j b_j\frac{1+(1-2j/d)^2}{2}\le1.
\]
第二式对可行型成立。取 \(C=d-2+2/d\)，内侧频率的加权代价至少为 \(C\)，最靠外的一对内侧频率取等。`top_control` 对所有 \(d\ge3\) 的可行型给最高振幅 \(a\le1\)，等号强制最高谐波。若平衡，则支撑性给 \(a\le\|P\|_B^2/2^{d-1}\)，`Balanced.top_bound` 得非谐波时 \(a\le1/(d-3+2/d)\)。`log_cos_increasing` 证实 \(x\log\cos(\pi/x)\) 在 \(x>2\) 上严格递增。于是 \(d\ge6\) 时 \(\cos^d(\pi/d)\ge27/64\)，`high_single_exclusion` 独立排除正好缺一条临界线的平衡型。

## 第十四批 18 个模块

`SmallCheb, SmallEnergy, SmallDerivatives, SmallMonotone, SmallArc, FullArc, CriticalFrame, ArcPacking, ArcProduct, SplitRotor, CriticalProduct, SineSplit, Interlacing, SineJensen, InterlaceProduct, ArcInterlace, SineProduct, CosineProduct`。入口 `StructureCompetition.BinaryForms.CosineProduct`。累计 191 份源清单 SHA-256 为 `4064d0a6a71adf7ee0517d466d1928e2e59ea55fb629a41a75a4f07fc647dd5a`。新增 18 次严格编译、72 项具名公理检查和 18 次逐模块重放均通过，累计 976 条具名证明。

**BINARY-CODIM-ONE §3。** 对 \(d=3,4,5\) 直接计算旋转前后相等的 Bombieri 能量，得到原文关于 \(s=b^2\) 的三个多项式和导数界。三次在 \(s=1/2\) 导数为零，利用立方函数的严格单调性处理。四次和五次分别使用 \(F\ge-1\) 和 \(F\ge-5/4\)。`cheb_distance` 验证系数邻域的连续性，`small_no_max` 在任意给定邻域构造能量更大的可行型。`codim_one_arc` 合并第十三批的高次排除，独立证明正好一条非活动临界线时不能局部极大。

**§4 式 (6)、(7) 和式 (8) 中的三角乘积。** `CriticalFrame` 对 \(d\) 条不同实射影临界线选一个活动端点 \(b\)，在 \((b,b+\pi]\) 内逐一列出临界角，再插入 \(b\) 闭合。两端均活动的临界弧共有 \(m\) 条，`CriticalFrame.missing` 得 \(r=d-m\le2l\)。`FullArc.length` 在开弧用精细 Bernstein 界控制 \(\arcsin P\) 的导数，弧长 \(h_i\ge\pi/d\)。中值定理在每条开弧给出样点 \(|G(\xi_i)|h_i=2\)，均值不等式推出 \(\prod_i|G(\xi_i)|\ge(2m/\pi)^m\)。

`exact_split` 由零线和一个附加值确定二元型。再取复点 \(i\) 比较最高振幅，`CriticalFrame.left_product` 得 \(|G(t)|=(da/2)\prod_{\gamma}2|\sin(t-\gamma)|\)。交错点按循环位移分组，用正弦的凹性与算术几何均值不等式控制各组。等距正弦乘积由 `sine_progression` 直接分解谐波得到，`CriticalFrame.arc_interlace` 给活动弧左端点的双乘积至多 \(2^m\)。对等距乘积求导给 `sine_grid`，对称折半给 `sine_half` 的 \(\sqrt d\)。`half_factorization` 和 `cosine_cap` 完成 \(4\prod_{j=1}^{m-2}2\cos(j\pi/(2d))\) 的尾段改写及阶乘上界。任意附加临界线与样点的几何估计留待下一批。

## 第十五批 8 个模块

`ShiftedArcs, CenteredArcs, ExtraDirection, Aggregate, FiniteRestriction, LogCap, LossBound, SquareRootLoss`。入口 `StructureCompetition.BinaryForms.SquareRootLoss`。累计 199 份源清单 SHA-256 为 `b42a799519ba4cf0a3c011961f249d2b8a204e318c69c0bb4b9db7e2981aaf6d`。新增 8 次严格编译、28 项具名公理检查和 8 次逐模块重放均通过，累计 1004 条具名证明。

**BINARY-CODIM-ONE §4 式 (8) 和 (9)。** 任选实角 \(\gamma\)，把每个样点放进 \((\gamma,\gamma+\pi]\)，所属整条闭弧平移相同的整倍半周期。平移后弧仍有互不相交的内部。若有 \(k\ge2\) 个样点到中心 \(\gamma+\pi/2\) 的距离至多 \(a\)，去掉最左一条弧后，其余 \(k-1\) 条弧的左端点均在长 \(2a\) 的中心区间中，且相隔至少 \(\pi/d\)。于是 \((k-2)\pi\le2da\)。反复去掉最远样点即可控制乘积，无需假设距离互异。`CriticalFrame.extra_product` 给式 (8)，连同 (6)、(7) 和精确分解得到
\[
 (2m/\pi)^m \le (da)^m B_{d,r}^{\,r}.
\]
这里 \(a\) 恢复为最高振幅。结合平衡非谐波的上界，`CriticalFrame.finite_restriction` 在 \(m\ge2\) 时给完整的式 (9)。

**式 (5) 的统一有限估计。** 取指数级数中第 \(r+1\) 项即得 \(B_{d,r}\le4(\sqrt d)^{r+2}\exp(\sqrt d/2)\)。若 \(l\le\sqrt d\) 且 \(d\ge16\)，则 \(r\le2l\) 给 \(m\ge d/2\)，由式 (9) 得
\[
 m(\log d-7)\le r\left(3+\frac{r+2}{2}\log d+\frac{\sqrt d}{2}\right).
\]
以 \(\log d\le2\sqrt d\) 控制右侧低次项。`Balanced.loss_bound` 对 \(d\ge16\) 的所有平衡非谐波型，只需临界射影方向数恰为 \(d\)，证明
\[
 \left(1-2(l/\sqrt d)^2\right)\log d\le16.
\]
当 \(l>\sqrt d\) 时左侧已非正。由此 `balanced_sqrt_loss` 和 `local_sqrt_loss` 给 \(\liminf l/\sqrt d\ge1/\sqrt2\)。取扩展实值下极限，包含比值趋向正无穷的情形。全程未调用局部极大全分类以排除假设。§5 的外部逆函数估计 (10)、(11) 尚未包含。

## 第十六批 40 个模块

`DiskPolynomial, DiskDerivative, DoubledFrame, Slit, DiskEquation, CompactGraph, RatioDerivative, RatioImplicit, RatioCover, RatioBranches, RatioUniqueness, DiskSymmetry, RatioPotential, DiskCluster, BoundaryBranch, ClosedRatio, ArcParameter, RadialSlope, RadialLift, AngularRatio, Landing, LiftedArc, BoundarySlope, Subarcs, EdgeSamples, ProjectiveEdges, EdgeGrid, GridSamples, GridSpacing, RankedKernel, PairedPoisson, PoissonReadings, PoissonAverage, KernelLimits, TangentMesh, TangentLimit, ExteriorBound, MissingArcs, SmallTangent, LogarithmicLoss`。入口 `StructureCompetition.BinaryForms.LogarithmicLoss`。累计 239 份源清单 SHA-256 为 `58c96d2568d5fa2fc5c897ed806c053bf541cc10809f335a14cd147ec2cde7c9`。新增 40 次严格编译、169 项具名公理检查和 40 次逐模块重放均通过，累计 1173 条具名证明。

**BINARY-CODIM-ONE §5 反演坐标。** 保留最高谐波的任意相位。把实角展开写成复多项式 \(H\)，使 \(H(e^{i\theta})=2e^{id\theta}P(\theta)\) 且 \(|H(0)|=a>0\)。角导数对应 \(K(z)=zH'(z)-dH(z)\)。\(K\) 非零且次数至多 \(2d\)，在已知临界方向的两倍共 \(2d\) 个单位圆点取零，故开盘内没有零点。令 \(z\) 与 \(q\) 为反演后的两个复变量，令 \(z=qT\)。求逆的方程化为
\[
 E(q,T)=H(qT)-(1+q^{2d})T^d=0.
\]
\(q=0\) 时方程保留有限极限 \(T^d=H(0)\)，无需预先选择最高系数的实相位。

**全盘延拓。** 加上 \(|q|\le1, |qT|\le1\) 得紧图。\(|T|>2\) 时 \(|q|<1/2\)，方程及 \(H\) 在闭盘有界给 \(|T|\) 统一上界。对 \(0<|q|<1\)，\((1+q^{2d})/(2q^d)\) 避开实线段 \([-1,1]\)，故图中必有 \(|qT|<1\)。由 \(T\partial_T E=K(qT)\ne0\) 得图投影在开盘上局部同胚。紧性给覆盖，开盘单连通，故任一指定点的比值根均有单值延拓。局部隐函数使连续的解自动全纯。取一个分支 \(B\)，所有分支均为 \(\zeta B(\zeta q)\)，\(\zeta^d=1\)。\(B\) 偶，\(Z(q)=qB(q)\) 奇。对闭盘每点，可能的边界极限根有限。若有两个不同聚点，取到其中一点的距离，避开全部有限候选值而夹在两聚点距离之间。开盘与任意小球的交连通，介值定理给该距离，紧性给额外聚点，矛盾。故分支连续延到闭盘。

**开弧提升。** \(U(q)=-\log|B(q)|\) 偶且调和，由 Schwarz 引理非负，且 \(U(0)=-\log(a)/d\)。每条整弧取递增匹配 \(P(y)=\cos(d\phi(y))\)，相位区间长 \(\pi/d\)。单位圆上 \(T=e^{iy}/e^{i\phi(y)}\) 是单根，开弧内 \(\phi'(y)>0\)。局部隐函数给的局部逆映射的径向对数模导数是 \(1/\phi'(y)>0\)，故从内侧足够近处其值落在开盘中。旋转分支只有有限个，沿径向取反复出现的一个，再由连续性得到圆上匹配。简单根的局部唯一性及开弧连通性使同一旋转适用于整条弧。将旋转吸收到相位中，`LiftedArc.slope` 给
\[
 \lim_{r\uparrow1}\frac{U(re^{i\phi(y)})}{1-r}=1/\phi'(y)-1 .
\]
\(Z\) 的奇性及原弧内部互不相交，保证提升区间模 \(\pi\) 也无内点重叠。

**有限采样的 Poisson 估计。** 每个提升区间等分成 \(n\) 段，每段用中值定理取一点使 \(1/\phi'\) 恰为对应原弧子段与该段的长度比。于是 \(mn\) 个点的上述极限之和至多 \(n(d-m)\)。对任意积分角 \(\gamma\)，将样点移到其右侧半周期，整段随之平移。若 \(k\) 个样点距中心 \(\gamma+\pi/2\) 至多 \(x\)，各段左端落入长 \(2x+\pi/(dn)\) 的区间，彼此至少相隔 \(\pi/(dn)\)。故 \(2dnx\ge(k-2)\pi\)。

在 \(0<r<\rho<1\) 用半径 \(\rho\) 上的 Poisson 公式，对互为对径的两个观测点取平均。核以中心距离 \(x\) 表示为
\[
 \frac{\rho^4-r^4}{(\rho^2-r^2)^2+(2\rho r\cos x)^2},
\]
在 \([0,\pi/2]\) 单调不减。先逐积分角按上述间距下界估计有限样点的核之和，再对非负 \(U\) 加权平均，常数部分恰乘以 \(U(0)\)。先令 \(\rho\uparrow1\)，再除以 \(1-r\) 并令 \(r\uparrow1\)。只对有限和逐项取极限，得
\[
 U(0)\sum_{j=1}^{mn-2}\sec^2(j\pi/(2dn))\le n(d-m).
\]
正切函数的导数给各段右端矩形下界，累加并令 \(n\to\infty\) 后，得到 \(\tan(m\pi/(2d))\,U(0)\le\pi(d-m)/(2d)\)。`CriticalFrame.exterior_upper` 对原框架 \(0<m<d\) 直接推出式 (10) 的上界，不需要平衡。`CriticalFrame.exterior_bound` 只在补上式 (10) 的下界时使用平衡和非谐波。这里的 \(d-m\) 就是原文的 \(r\)。

**式 (11)。** 满弧数不超过活动线数，饱和必为谐波。对任一 \(0<b<1/\pi\)，假设 \(l\le b\sqrt{d\log d}\)，则 \(x=\pi(d-m)/(2d)>0\) 满足 \(dx^2\le(\pi b)^2\log d\)。取 \(1<\mu<1/(\pi b)^2\)，充分大的 \(d\) 有 \(x<\pi/2\) 且 \(\tan x\le\mu x\)。于是式 (10) 要求 \(\log d-1\le\mu(\pi b)^2\log d\)，矛盾。`balanced_log_loss` 与 `local_log_loss` 得 \(\liminf l/\sqrt{d\log d}\ge1/\pi\)，使用扩展实值下极限。此处不依赖局部极大总分类。

## 第十七批 21 个模块

`ModeAllowance, ModeShare, LargestShare, RelativeEnergy, DerivativePeak, CriticalModes, ModeCircle, HarnackLower, HarnackModes, ChooseScale, ModeTail, ModeHead, ExponentialLoss, BinomialPeak, EntropyWindow, LogThresholds, HighFrequency, EntropyGap, LowFrequency, CriticalExpense, Concentrated`。入口 `StructureCompetition.BinaryForms.Concentrated`。累计 260 份源清单 SHA-256 为 `7fe11baa591fcea9cde4f1bae38d440f430a741c91618cfa8032a1ebd70939f6`。新增 21 次严格编译、96 项具名公理检查和 21 次逐模块重放均通过，累计 1269 条具名证明。

**BINARY-ASYMPTOTIC §1 和 BINARY-EFFECTIVE 式 (1)–(4)。** 以 \(\mu=M/2^{d-1}\) 表示归一化能量。提取平衡表示的 Fourier 系数，`FourierData.allowance` 给 \(e_j a_j=2|A_j|\le\mu\binom dj\)，振幅为绝对值，常数项的 \(e_j=2\)。`total_power` 给 \(\sum e_j a_j^2\le2\)。`Dominant` 取能量和式中最大的一项，`amplitude_lower` 与 `weight_window` 给 \(a_k\ge1/(d+1)\) 及 \(1/(d+1)\le\mu\binom dk\le2(d+1)\)。平衡给 \(M\ge1\)，尾部代价给 \(\mu\le a^2+2(1-a^2)/d\)。非谐波平衡在 \(d\ge8\) 时有 \(\mu\le3/d\)。实临界方向恰有 \(d\) 条且活动超过一半，必有一条两端活动的临界弧，因而 \(\max |G|\ge2/\pi\)。结合精确乘积给 \(a\ge1/(d\,2^d)\)，`CriticalFrame.rates` 控制两种对数率。

**零指数率及高频端。** `criticalModes` 在 \(z=e^{2it}\) 取值 \(e^{idt}G(t)/d\)。它与第十六批 \(K\) 有 \(2d\,\mathrm{criticalModes}(z^2)=iK(z)\)，故开盘内无零点。边界模至多一，中心模 \(a/2\)。`harnack_disk` 用较小圆上的 Poisson 公式取得下界，再令圆半径趋于一。任意半径上的等距 \(d+1\) 点离散提取给出同样的系数模估计。特别在半径 \(1/4\) 有
\[
 a_j\le \frac{2d}{d-2j}\,4^j(a/2)^{3/5}\quad(2j<d).
\]
对 \(d\ge10^6\)，若 \(q=-\log\mu\le d/20\)，则 \(q>12\)。\(j\le q/3\) 时几何级数给振幅和至多 \(2e^{-0.13q}<1/2\)，故这些项贡献小于 \(\mu/2\)。令 \(j_0=\lfloor q/3\rfloor+1\)，有 \(48j_0\le d\)，由 \(\binom d{j_0}\ge48^{j_0}\) 得其余项贡献小于 \(\mu/4\)。`CriticalFrame.exponential_loss` 由此证明 \(q>d/20\)，直接排除零指数率。

**熵估计与低频端的预备界。** 在二项分布参数 \(k/d\) 下直接比较相邻质量，证明第 \(k\) 项最大，给全部 \(0\le k\le d\) 的上下熵界。令 \(\beta=(d-2k)/d\)。高频端得 \(\log\binom dk>0.049d\)，由 \(\mathcal H(1/200)<0.032\) 推出 \(\beta<99/100\)。低频端对 \(I(\beta)=\log2-\mathcal H((1-\beta)/2)\) 用二阶导数证明 \(I(\beta)\le\beta^2/(2(1-\beta^2))\)。若 \(\beta\le1/48\)，`Dominant.low_energy` 给 \(\log(\pi dM/2)\le0.00026d\)。任取 \(|G(t)|\ge2/\pi\) 的角度，`CriticalFrame.expense` 对每个扇区半宽 \(x\in(0,\pi/2)\) 给偏离 \(t+\pi/2\) 至少 \(x\) 的临界线数乘 \(x^2/2\) 不超过 \(\log(\pi dM/2)\)。因此半宽 \(\pi/8\) 外的临界方向严格少于 \(d/280\)。这些定量引理均未使用局部极大总分类。低频端的最终矛盾和中间区间的曲率界尚待后续模块。

## 第十八批 23 个模块

`VerticalWindow, WindowDerivative, WindowValue, TestPlane, WindowPlane, SymmetricDifference, PlaneTests, Annihilation, RadialUpper, AbsolutePowers, DifferenceMVT, ProjectionMVT, ProjectionFactors, ProjectionLower, UnitGrid, GridCharts, GridProduct, GridWitness, MeanProjection, MeanDifferences, MeanCover, RadialLower, LowExclusion`。入口 `StructureCompetition.BinaryForms.LowExclusion`。累计 283 份源清单 SHA-256 为 `3fbc6c53bc0a793a0f3bceb61d2ed2766ba326a88f058b016b18b1fa29f87cff`。新增 23 次严格编译、84 项具名公理检查和 23 次逐模块重放均通过，累计 1353 条具名证明。

**BINARY-EFFECTIVE §2 的低频矛盾。** 这里改用实平面上成对的中心差分处理奇偶两种次数，保留原稿的 \(d\ge10^6\) 与 \(\beta\le1/48\) 门槛。设 \(G=T'\)，取 \(|G(t)|\ge2/\pi\)，记半宽 \(\pi/8\) 的竖直扇区外全部临界角为 \(J\)，\(m=|J|\)。若 \(\log(\pi dM/2)\le0.00026d\)，则 \(280m<d\)。在 \([t+\pi/4-0.006,t+3\pi/4+0.006]\) 内，扇区内每个临界方向贡献的正弦因子至多 \(0.93\)。由乘积式有 \(|G|\le e^{-0.069d}\)。活动方向过半，窗内至少有一个活动方向。在距 \(z_0=e^{i(t+\pi/4)}\) 不超过 \(1/280\) 的实平面圆盘中，齐次型 \(F\) 与某个固定符号乘径向函数 \(I(z)=\|z\|^d\) 相差至多 \(2e^{-0.065d}\)。

对每个 \(\alpha\in J\) 沿 \(v_\alpha=e^{i(\alpha+\pi/2)}/(2d)\) 施加两次 \(\Delta_v f(z)=(f(z+v)-f(z-v))/2\)，合成记为 \(D\)。总位移至多 \(m/d<1/280\)。平衡表示中扇区外的投影幂被精确消掉，余下每个投影模至多 \(0.93\)，质量为 \(M\)。`CriticalFrame.radial_upper` 得
\[
 |DI(z_0)|\le3e^{-0.065d}.
\]

**下界独立于二元型。** 对任意 \(m\) 个角度的列表和任意单位点 \(e^{it_0}\)，投影幂 \(f_s(z)=|\operatorname{Re}(ze^{-is})|^d\) 的差分在该点等于
\[
 \frac{(d)_{2m}}{(2d)^{2m}}
 \prod_{\alpha\in J}\sin^2(s-\alpha)\, |\xi|^{d-2m},
 \qquad |\xi-\cos(t_0-s)|\le 1/280 .
\]
`paired_power` 逐次用实中值定理，包括零投影及奇数次数时过零的情形。于是所有 \(s\) 都给非负差分。若 \(|s-t_0|\le0.08\) 且正弦乘积的模至少 \(100^{-m}\)，则 \(|\xi|\ge0.99\)，前面降阶乘与步长之比至少 \(4^{-2m}\)，故 \(Df_s(e^{it_0})\ge e^{-0.054d}\)。

任意起始角 \(s\in[0,2\pi]\)，取 \(k=\lfloor64s\rfloor\le512\)，平移 \(t_0-1/16-k/64\)，再加 \(j/(8m)\)（\(0\le j\le m\)，\(m=0\) 单独处理）。这些点都在目标弧上。把各 \(\alpha\) 代表元取至 \(t_0\pm\pi/2\)，弧上距离不超过正弦绝对值的两倍。放大 \(8m\) 倍后，距离乘积来自单位网格上的首一多项式，其 \(m\) 阶前向差分为 \(m!\)，故有一点模至少 \(m!/2^m\ge(m/6)^m\)。还原尺度即得所需的乘积下界。

对 \(513(m+1)\) 个平移的非负差分求和积分。每项角积分都等于 \(C_dDI(e^{it_0})\)，其中 \(C_d=\int_0^{2\pi}|\cos s|^d\,ds\in[0,2\pi]\)。点态和至少 \(e^{-0.054d}\)，而 \(513(m+1)\cdot3 e^{-0.065d}<e^{-0.054d}\)。这给 `radial_lower`，与上界矛盾。`CriticalFrame.heavy` 因而严格反转前述轻能量假设，再用上批的 `Dominant.low_energy` 得 `Dominant.low_excluded`。本论证不调用总分类，也无需另假设平衡表示的支撑等距。尚余中间频率的曲率估计。

## 第十九批 14 个模块

`LogChord, RadiusChord, RootsChord, CriticalChord, FrequencyPhase, PhaseGap, TiltWeights, TiltTerm, TiltBand, LogBand, CurvatureBudget, InteriorExclusion, Effective, Asymptotic`。入口 `StructureCompetition.BinaryForms.Asymptotic`。累计 297 份源清单 SHA-256 为 `b8bd689a8ea7b48762977fe36738e8d02b8be2d40889f228fd84acb0d2226bdb`。新增 14 次严格编译、50 项具名公理检查及 14 次逐模块重放通过，累计 1403 条具名证明。

**BINARY-EFFECTIVE §3。** 用 \(s=\tanh\tau,\ r=(1-s)/(1+s)\)，在 \(|z|=1\) 处直接研究
\[
 F_z(s)=d\log(1+s)+\log|\mathrm{criticalModes}(rz)|,\qquad
 \Psi(s)=d\log(1+s)+k\log r.
\]
第一个量等于原稿取角度最大值之前的量减 \(\log d\)。这样 \(s=1\) 直接落在多项式中心。临界多项式恰为 \(d\) 次，所有根 \(w\) 的模为一。按重数分解，用
\[
 (1+s)^2|rz-w|^2=|z-w|^2+s^2|z+w|^2
\]
和对数凹性得到每个因子关于 \(\log s\) 的支撑线。取 \(s=\beta/4,\beta,1\)，`mode_chord` 对同一角度逐根求和，权重为 \(-\log\beta\) 与 \(\log4\)。

当 \(0<s\le\beta<1\)，对 \(j\le k\) 有 \(\binom dj r^j\le\binom dk r^k\)，其余项使用 Fourier 系数的统一上界。`log_band_upper` 给每个角度 \(F_z(s)\le\Psi(s)+2\log(d+1)\)。用角度极大点及离散系数提取，`log_band_lower` 给某个角度 \(F_z(s)\ge\Psi(s)+\log(\beta/(2(d+1)))\)。由能量界 \(F_z(1)\le\log M\le\Psi(\beta)+2\log(d+1)\)。其中 \(\Psi(\beta)=dI(\beta)\)，\(\Psi'(s)=d(\beta-s)/(1-s^2)\)。加上 \(d(\beta-s)^2/2\) 后在 \([\beta/4,\beta]\) 非减，所以 \(\Psi(\beta)-\Psi(\beta/4)\ge9d\beta^2/32\)。

令 \(L=-\log\beta\)。在中间取达到下界的角度，另两端用对所有角度的上界，得到
\[
 L\frac{9d\beta^2}{32}\le (L+\log4)\log\frac{2(d+1)^3}{\beta}.
\]
当 \(1/48\le\beta\le99/100\)，右端严格小于 \((L+\log4)\,47d/10^6\)。以 \(1/4\) 为分界分别有 \(L+\log4\le2L\) 与 \(L+\log4\le140L\)。有理数精确比较产生两处矛盾，覆盖分界点及两端。

**定理及依赖核对。** `Balanced.effective` 对 \(d\ge10^6\)、有 \(d\) 条临界线且接触过半的平衡型给出纯谐波结论。`LocalMaximum.effective` 保留原稿的临界线假设并从极大性取得接触数。`effective_ratio` 再用角导数实根定理去掉这一假设，配合常值情形和径向例外，并用 Fourier 能量估计直接证明谐波全局最优。`asymptotic_ratio` 由显式次数界推出 BINARY-ASYMPTOTIC 的充分大次数分类，采用定量证明，没有另行形式化原稿的子列极限推导。在私有编译环境中从该入口跟踪型别与证明项对本包声明的依赖，共 1108 个，包含 `Dominant.high_excluded`、`low_excluded`、`interior_excluded`。在 `Classification` 模块中只用 `Harmonic`、`RadialPoint` 两个定义及 `radial_class` 和它的辅助项，未用 `local_iff`、`LocalMaximum.is_wave`、`GlobalMaximum.is_wave`、`ratio_classification` 或 `wave_global`。
