# 第十章铅笔选择补篇八　七门筛选与固定目标罚项的反向蕴涵

承接[主图坐标和固定目标罚项](PENCIL_SPHERE.zh.md)。固定研究稿 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree/`，对照 `SEVEN-FLAG.md` 第 1 节、`PAIR-OBSTRUCTION.md` 第 6 节、`SEVEN-COMPETITION.md` 第 1 节。命名空间为 `StructureCompetition.PencilSelection`。

## 一、从真实程序得到有限筛选

这里的代数独立性用于检查精确实输出 \(p\) 的 45 个系数。`independent_ae` 证明此条件在整个次数至多 44 的实系数空间中几乎处处成立。有理多项式关系可数，每个非零关系的实零集为零测集。证明使用系数映射的满射，避免在环境的 65 个坐标上错误地要求独立。`semi_allTargets` 对七门可达集作实投影。中间读出使用 129 行并同时追踪有限个读出，每一步都共享同一个乘积。自动次数上界 \(2^7=128\) 保证末端的相等检验覆盖所有行，包括所有目标以上的抵消。

`recorded_history` 删除冗余门，将有效门的两个输入改成首一且常数为零的读出，按次数 \(a\ge b>0\) 排列，保持整个新空间。记录的第三个数 \(z\) 为消去旧主元后的新次数。每个主元 \(i\) 有一列 \(e_i\)，其第 \(i\) 行为一，其余主元行为零。设旧主元集为 \(D\)。

* `DropTest` 要求 \(z\notin D,\ z\le a+b\)，严格下降时 \(a+b\in D\)。若 \(a=b\)，\(2a\in D\)，其余主元至多 \(a\)，记 \(d\) 为 \(a\) 之前的最大主元。考察首次实际产生 \(2a\) 的门，其两输入必同为 \(a\) 次。两次乘积相减并消元后可写为 \(p_a t+L\)，其中 \(\deg t\le d,\ \deg L\le\max(a,2d)\)。故 \(z\le a+d\)，且 \(z>\max(a,2d)\) 时 \(z-a\in D\)。
* `Funded.step` 为每一步记录一个由有限个实标量在有理数上生成的域，域内能够恢复新的全部主元列。可记录两输入各自严格介于零和首项之间的主元系数，也可只记录新列的自由行，`gatePrice` 取两种上界的较小者。第二种记录从 \(0,\ldots,z-1\) 去掉旧主元，另有两处节省。当 \(D=\{0,1,2,4\},\ (a,b,z)=(4,4,8)\)，第 7 行已由四次列确定。当 \(D=\{0,1,2,4,8,16\},\ (a,b,z)=(8,8,12)\)，新列 \(w=HL+K\)，其中 \(H=e_8\)，四次 \(L\) 常数为零，\(K\) 次数至多八，三者次高行均满足旧四次斜率约束。第 11 行先由首项决定，第 10、9 行确定 \(L\) 的剩余两项，第 8 行确定 \(K_8\)，再由 \(K_7\) 恢复 \(w_7\)。
* 长 \(n\) 的有效程序有 \(n+2\) 个主元，下一步费用至多 \(2n\)。故累计 \(k\le n(n-1)\)。若 45 个输出系数独立，则终端须满足
  \[
  44\in D,\qquad45\le k+|D\cap[0,44]|.
  \]
  末端旧读出只可记录至 44 行。此项限制确有作用，例如主元先后为 \(2,4,8,16,32,48,44\) 的候选路径在 \(k=36\) 时只能再付八项。由终端预算知有效长度恰为七。反推任一前缀必须有 \(n^2\le k+n+6\) 且 \(\max D\cdot2^{7-n}\ge44\)。

`gate_unique` 用 `decide +kernel` 对有限布尔检验求值。`GateHistory.filtered` 逐步证明实际程序必经过该检验，故 `independent_flag` 给出唯一剩余次序。按时间正序为

\[
 (1,1,2),\ (2,2,4),\ (4,4,8),\ (8,4,12),\
 (12,12,24),\ (12,12,20),\ (24,20,44).
\]

## 二、过渡到主图与零测例外

由第五门为 24 次，第六门的两个十二次输入都属于第四空间 \(U\)。末门的 24、20 次首一输入 \(f,g\) 给出模 \(U\) 的一组基。对一般自由读出，写成
\[
 u+cAf+cBg+c\,fg=c(f+B)(g+A)+(u-cAB),
 \qquad  u\in U,\quad c\ne0.
\]
将整个程序共同平移并居中首个因子，`LowBase.ordinary` 证明恢复空间就是平移后的 \(U\)。因此 `independent_ordinary` 给出通常主图精确输出，`independent_seven` 给出双标记主图闭包中的点。

记 \(S\) 为实际七门输出、\(G\) 为通过检验的实际双标记输出。`missed_thin` 由代数独立点稠密及双标记与通过检验的双标记闭包相等，推出 \(S\setminus G\) 内部为空。该差集半代数，有限个非恒零符号测试在其公共非零处局部不变，故它们的乘积在 \(\overline{S\setminus G}\) 恒零而几乎处处非零。`bad_polynomial` 给出了这个多项式。`bad_angle` 利用闭例外集的非零缩放不变性，证明其与单位球面的交为球面零测集。`guarded_sphere` 无需先假设稠密，就得到几乎处处 \(S,G\) 的成员资格相同，且各自闭包的成员资格也相同。

`exceptional_cover` 解除上一批遗留的前提。`full_penalty`、`full_residual_price`、`full_single_price` 证明 `PAIR-OBSTRUCTION.md` 式 (9) 的两种原始范围，以及保留全部通过检验的实际标记对的任何限制 \(R\) 下的版本，
\[
 E_7\le\operatorname{ess\,sup} D_R,\qquad
 E_7=0\quad\Longleftrightarrow\quad \operatorname{ess\,sup} D_R=0 .
\]
`full_zero_iff_chart` 同时给出 \(E_7=0\iff E_*=0\)。这些命题不判定 \(E_7\) 是否为零，也不要求每个目标均有实际双标记分解。

## 三、作者核验

沿用 208 源的工具链与严格选项。分两段在新目录增加 19、9 个源模块，旧制品仅复用逐源一致的部分。所有新增模块均以 Lean 4.37.1 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 单线程编译、逐模块加锁重放。入口 `FiniteCover`、`GuardedSphere`。公共导入 1,424 条具名证明，新增 140 条。全导入 3,627 个互异常量，含 2,435 条定理常量。`collectAxioms` 与 `#print axioms` 逐项一致，159 项无公理、166 项仅 `propext`、18 项仅 `propext` 与 `Quot.sound`、2 项仅 `propext` 与 `Classical.choice`、3,282 项依赖三项标准公理。

以 `StructureCompetition/PencilSelection/` 起算并按完整路径排序，新增 28 源的清单 SHA-256 为 `2bd0609cfc2b3e18300cbf821219d43353511f253961d35d332a986f8a742a08`，合计 236 源为 `beea6c7b7dc9c191e91d00b4a69574450c22bb0e5da4b3c8bece77fe15439948`。

```text
ColumnStep FifthGap GapRows GateBudget GateCeiling GateCheck GateCleaning
GateFilter GateHistory GatePrice GateReadout GateRows GuardedSphere IndependentReduction
IndependentTargets LowBase PivotAlignment RecordedColumns RecordedScalars RepeatedDrop
SevenExceptions SevenFlag SevenImage SevenProjection SevenWindow SquareExpansion
TallPeak ThinPolynomial
```
