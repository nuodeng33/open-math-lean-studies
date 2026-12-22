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
