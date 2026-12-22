# 第九章二元因子张量的独立复现

**验收结果**　82 个模块均由独立目录严格编译并逐项重放。用公开入口 `StructureCompetition.BinaryMode.SharpStability` 重述 16 个原始目标，全数通过。覆盖局部极小必为全局极小、极值与等号分类、最近秩一张量、三次阶下降及最优性、式 (7) 的稳定性和矩形例的最优阶。奇数方形情形还得到常数 9。

## 原始对象与复现输入

预先从 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 独立读取 `StructureCompetition/BINARY-MODE.md`，SHA-256 为 `95acc221b974e66265ded360aa5e0435f561a73725a329ef1e9fb16dddcd149c`。先记录 $m\ge n\ge2$、实数、全张量、非零目标、乘积测试的谱范数、Frobenius 距离、两个例外维数和所有扰动预算的量词，再核对证明。未使用其他审稿结论。

初始 51 份源码及项目锁取自 `7194b6ab5438cd5cac55753bae707e3787be7f29` 的 `StructureCompetition/Lean`，补入冻结的 `Entry Diagonal CubeProbe StarBound CubicSharp CubeFamily CubeWitness`。随后逐次增加稳定性 21 份和 `RankTwo Tilted SharpStability` 三份。各次输入都先按 SHA-256 核对，追加时确认前一批每个字节与已复验版本相同，并将自己的上游对象逐字节比对。独立目录保留每批的逐模块日志。下表清单只使用文件名，按名称升序连接小写源码 SHA-256、两个空格、文件名和 LF。

|公开入口|模块总数|清单 SHA-256|公开证明|全常量|定理常量|源码具名证明|
|---|---:|---|---:|---:|---:|---:|
|`CubeWitness`|58|`c36b0702f4f83b3eba6cbd2f2e7cdf137b82918b9e36844e8c1036d388c003c0`|317|726|637|326|
|`Stability`|79|`77d36b7bce2c69baa48e226a7db819c5046baafd547176d7247f5f7bcdc1ecf4`|419|963|836|429|
|`SharpStability`|82|`cba856a602714ccf2ad2a5e72a7e5641ec3ec5a4a32f7915b2784d87376fcadd`|433|983|855|444|

## 数学核对

- `Core` 的 `Tensor m n` 是从 $\mathbb R^2\otimes\mathbb R^n$ 到 $\mathbb R^m$ 的实连续线性映射。`energy` 是 $T^*T$ 的迹，由正交基计算等于全部系数平方和。`spectral` 只在两个单位向量的纯张量上取输出范数的上确界，紧性证明达到。`LocalMinimum` 在全体非零张量上取局部极小。有限维性使通常算子范数拓扑与 Frobenius 拓扑一致。没有要求三个因子对称。
- `Completion` 对第二输入维数归纳，得到补充行 $D$，使对所有实输入都有 $\|T(x\otimes y)\|^2+\|D(x\otimes y)\|^2=\|x\|^2\|y\|^2$。`feasible_iff_completion` 也给出反向。`Gram`、`SkewBlock` 把偏离恒等的部分识别为反对称交叉块。这个因子化形式允许奇异补全，主定理不依赖正定性或简单奇异值。
- `ThirdOrder` 逐条检验从当前点出发、零点可微、正侧充分小时可行的曲线。若能量增量下界为 $t^p f(t)$，$p\le3$ 且 $f$ 在零点连续，则要求 $f(0)\le0$。`maximum_third` 从真正的局部最优推出此条件。`Stationarity`、`TieVariation`、`TieScalar`、`Squeeze` 等处理等能的行和剩余方向。补全行非零时，`missing_pair` 得到消失的乘积输入，`one_hidden` 证明补全能量为一，`other_column` 强制 $m=n$。`PartialComplex` 与 `Parity` 在余维一子空间得到正交复结构，故 $n$ 为奇数。整个推导没有舍去重根情形。
- `local_iff_global` 对 $0<n\le m$ 成立。`local_iff_value` 在 $T\ne0$ 时给出谱范数与 Frobenius 范数之比的平方恰为 $1/b_*$，其中 $b_*=2n-1$ 仅在奇数方形时成立，其余格式 $b_*=2n$。`Sharp` 独立给出达到性。谱范数归一后，普通情形由 `local_ordinary` 给出正交乘法的双向判定，例外情形由 `odd_orbit_iff` 给出唯一正交轨道。`model_contacts` 的 $x_1=0$ 或 $\langle v,y\rangle=0$ 对应原式 $yu=0$。这里 $x_1$ 是从零开始的第二个二元坐标。
- `Projection` 与 `Nearest` 的最近性在包含零的整个秩一锥上比较，距离采用 Frobenius 范数。`unit_distance` 给出单位目标的距离平方。`common_contact_factor` 给出一个固定的第二因子适用于所有二元方向。`nearest_family` 使用 $(1,s)$ 的归一化方向和横向向量 $(-t,1)$ 区分不同投影，给出由实数单射参数化的最近张量族。后两项使用 $n\ge2$。
- `cubic_descent` 对每个非零、非全局最优的 $T$，先选依赖于 $T$ 的正 $c,\delta_0$，再对每个 $0<\delta<\delta_0$ 构造同一 Frobenius 球面上的 $U$，使 $\|U-T\|_F\le\delta$ 且比值至少降低 $c\delta^3$。这里径向归一后的位移仍由可微曲线的局部线性界控制。
- `diagonal_entry` 使用两个对角元为一、其他为零的真实 $2\times2\times2$ 张量。其比值平方为 $1/2$，全局最小平方为 $1/4$。`stars_partition` 分别收集两个对角元相邻的三个坐标，恰好覆盖其余六项。`diagonal_gain_bound` 对全闭球内的任意扰动给出比值改进不超过 $200\delta^3$，其中 $0\le\delta\le1/2$。`exact_cubic_order` 将此上界和同球面上的下界合并。`cube_witness` 另对零点解析的显式曲线验证 $|t|\le1$ 全区间可行及能量 $2+2t^3/(1+t^2)$。
- `ordinary_stability`、`odd_stability` 用反对称平面的成对低方向与实际核空间进行比较。`weighted_floor` 对核空间正交系求和，适用于任意给定的张量。普通情形低方向代价至多为补全能量的两倍。奇数方形时令 $\eta=\|D\|_F^2-1$，成对代价至多为 $\eta$，`axis_choice` 可另选一个单位方向，其 $T$ 像的平方范数至多 $3\eta$。`odd_clamp` 得到距离平方不超过能量差加 $8\eta$。取到的张量能量为 $2n-1$，故总界为 $9\eta$。`stability_nine` 与 `stability` 分别给出加强的 5、9 和原稿的 5、24。输入和比较点都要求谱范数为一。
- `global_rank_two` 对 $m=3,n=2$ 的所有归一全局最优张量证明矩阵秩至多二。`tilted_floor` 对每个单位输出方向 $w$ 证明 $\|T^*w\|^2\ge s^2/2$，从而与任意缺少一个输出方向的矩阵相距至少该平方距离。`stability_example` 验证原角度曲线。`sharp_stability` 对任意 $\eta\in[0,1]$ 选 $s=\sqrt\eta$、$c=\sqrt{1-\eta}$，精确达到此亏损，并同时对所有归一全局最优点给出距离平方下界 $\eta/2$。

## 机器复验与边界

Lean 4.37.1 提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。依赖锁 SHA-256 为 `73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4`，核对每个依赖的提交与跟踪文件状态。按本地导入图拓扑排序，单线程执行 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`，均无警告。三批编译的新增模块分别为 58、21 和 3 个。逐模块 `leanchecker -v` 的日志模块名并集与 82 个目标完全相符，没有重复或遗漏。82 份源码共 6485 行，复验结束逐一对照冻结树。

逐批单入口核对公开证明的 `#print axioms`。第二批首次生成公开名单时，复现脚本漏掉 `SkewSet` 子名字空间。修正私有脚本为按完整名字空间生成名单后，重编第二批并验收。本次未改待验源码。另用 `import all` 审计每个声明的 `collectAxioms` 与 `#print axioms` 返回值，按模块名和行号核对具名证明。最终 983 个常量互异，公理只用 `propext`、`Classical.choice`、`Quot.sound` 的子集。最终外部文件只导入 `SharpStability`，16 个重述目标严格编译均通过。

本次验收原稿实张量结论。补全、并列奇异值和稳定性在 Lean 中采用直接的等价或加强路线。没有把原文引用的文献优先权或每一条中间矩阵不等式另列为已形式化定理。
