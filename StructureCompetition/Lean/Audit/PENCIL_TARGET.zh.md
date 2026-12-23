# 第十章铅笔选择补篇十一　同一弱解覆盖每个实方向

续[每个中心目标的一个实际乘积方向](PENCIL_ONE.zh.md)和[有界解析规则](PENCIL_ANALYTIC.zh.md)。固定研究稿 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `PENCIL-SELECTION.md` 第 1–3 节及第 4 节的上界、`PAIR-OBSTRUCTION.md` 第 1–6 节的四项检验和精确弱解存在性。命名空间为 `StructureCompetition.PencilSelection`。

## 一、结论

`one_pair_every_direction` 对每个实首一中心 44 次多项式 \(Y\)，先给出**同一个**四门前缀 \(P\)、次数分别为 24、20 的首一弱因子 \(F,G\in V^2\) 及 \(w\in V\)，满足 \(Y=FG+w\)。固定这些数据后，对每个 \((a,b)\ne(0,0)\) 及任意实下界 \(R\)，存在
\[
 E_1,E_2\in\langle LX^2,LX,X^3\rangle,\qquad aE_1+bE_2=0 ,
\]
使 \(F+E_1,G+E_2\) 由原四门加两个首一十二次乘积给出。两个位置不同且间距大于 \(R\)。每个新因子的第七行及以上均保持原值，整项 \(aF+bG\) 也保留。`all_target_selection` 对有界目标给出统一的充分负参数尾段。每个固定解和间距要求都有两条有界解析规则和有限弧覆盖。

`chosen_pencil` 把上述弱解与四项 `PairGuards`、原有真实标记、任一单独读出的六门精确实现及整个八维空间的七门实现合在同一组量词下。`exact_weak_target` 对任意恰 44 次实多项式，撤销首一化及中心平移，得到通过检验且有至少一个乘积方向的真实弱分解。故式 (9) 所用弱分解在这些目标上确非空。这里没有主张两个**未经改动**的因子已经联合可达。乘积 \((F+E_1)(G+E_2)\) 允许变化。

## 二、平方坐标与数值条件

以原上乘积 \(A=(T+u_1)(T+u_2)\) 为零点，在 \(A+tG\) 上读平方数据。`SexticRows` 把六次式写为 \(LX^2,LX,X^3\) 和旧四次空间之和。若 \(a\) 为下因子中与 \(H\) 相乘的短多项式，则
\[
 r=-(a_3-a_6e-a_5d)/h,\qquad \beta=(a_6+ru,a_5+rv)
\]
给出交项的四次坐标和两个低坐标。`lower_reading` 由 \(L^2-H\) 的精确恒等式扣除 \(T(H+rL+\beta_1X^2+\beta_2X)\) 和六个低行坐标，余下项逐项在 \(V\)。上乘积用 `polar_mem`。`seed_realizes` 对所有实 \(t\) 给真实的平方方程。

区间中点与半径以 \(2^{-224}\) 为单位。对整数除法先证明商距真值至多一个单位。乘法用 \(|a|s+r|b|+rs\) 控制未缩放误差，再向外取整。倒数只在半径严格小于中心绝对值时可用，失败标志随全部运算传播。每个 `CheckedScalar` 包含实值、整数包络和对该实值有效的证明。求值时的区间只依赖整盒，不能用中心值代替样点。使用 `decide +kernel` 核验以下条件。

* `seed_infinity` 给 \(\det(B',\beta)\ne0,\ \lambda\ne r\)，`seed_discriminant` 给 \(0.016<\operatorname{disc}p<0.017\)。`seed_brackets` 在两个半径 \(2^{-60}\) 的区间端点验证符号相反，并用介值定理得到两根。
* `seed_root_pair` 证明两根分别落在 \((0.23,0.25),(0.36,0.38)\)。两根均简单，\(C_i,m_i,\alpha_i,\nu_i,j_i\) 非零，\(\alpha_-<0<\alpha_+,\ j_->0>j_+\)。另有 \((r-j_-/(h\alpha_-))-(r-j_+/(h\alpha_+))>0.013\)，故对应比值不同。所有结论统一覆盖规范化的闭盒。
* `seed_guards` 对实际 \(F,G\) 证明商的 6、7 两行、\(\chi\) 及混合行列式非零。矩阵证书给出的每行变化上界也用于包住实际系数。`checkedSeries_val` 逐项复核有限递推与真实 Laurent 商相同。`checkedMinor_val`、`commonMinor_val` 将平方根递推、余量和混合行列式接回实际因子。中间候选曾在比较两个深层展开式时耗时过长，最终用 `sameBox_series` 归纳证明每项包络一致。

## 三、恢复原尺度

令 \(s>0\) 为复原倍数。位置乘 \(s^4\)，投影平方数据的六行分别乘 \(s^8,s^{14},s^{15},s^{18},s^{19},s^{21}\)。`Realizes.scaled` 在全部实参数上成立，最后的 \(V\) 余项按 24 次权重变换。根处 \(C_i,\alpha_i,\nu_i,j_i\) 各乘 \(s^{21},s^{20},s^{12},s^{29}\)。平行检验中 \(\lambda,r\) 同乘 \(s^4\)。可直接在原尺度上应用解析规则定理。给 \(A\) 加 \(b_0G+w_0\) 后使用已证方向变换。`WeakRecipe.guards` 按降阶次数证明商递推的齐次性，四项检验量分别乘 \(s^6,s^7,s^5,s^{18}\)。

本篇只给两条解析规则的充分性、六门单独实现与七门同时实现的上界。尚须证明这个系列只有一个原标记、整个八维空间的六门闭包排除及一般目标的五门排除。这些结论不涉及判定完整七门误差的正负。

## 四、作者核验

入口 `TargetPencil`。基线 270 源，分 12、12、4 项在新目录复编重放，只复用逐源一致的旧制品。Lean 4.37.1 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 单线程编译，逐个模块加锁 `leanchecker -v`。公共导入 1,738 条具名证明，新增 134 条。全导入 4,721 个互异常量，含 3,073 个定理常量。`collectAxioms` 与 `#print axioms` 逐条一致。399 项无公理，237 项仅 `propext`，20 项仅 `propext` 与 `Quot.sound`，14 项仅 `propext` 与 `Classical.choice`，4,051 项依赖三项标准公理。

按 `StructureCompetition/PencilSelection/` 起算的相对完整路径排序，新增 28 源清单 SHA-256 为 `638ee723eebdce388bc2b2951154ce1ccfb1965a40d32c346ef5fb59e4ee5127`，全部 298 源为 `63c3bfd2d2cf5c36a997d48c439be76407200b759726679ce4fd18c660e4aa22`。

```text
AllTargets CheckedChart CheckedFrame CheckedMinor CheckedPrefix CheckedScalar CheckedSeries
DyadicRounding Enclosure FactorChecks JetEnclosure LowerReading RootChecks RootWindows
ScaledChart ScaledGuards ScaledInfinity ScaledOdd ScaledRatio ScaledRealization ScaledRoots
ScaledRows SeedChart SeedInfinity SexticRows TailGuards TargetPencil UniformRows
```
