# 第十章一般读出模型和有限策略下界

**本批结论**　对于任意非空实线性读出空间族及正整数 $k$，已在有限维实内积空间中证明
$$
 w_1\sin\!\bigl(\pi/(2k)\bigr)\le w_k.
$$
若 $w_1>0$，每个有限 $k$ 的共享误差都严格为正。若每个目标分别属于至少一个给定读出空间，则自适应误差为零。这两个断言允许使用同一族。

## 来源和量词

原稿为 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 中 `StructureCompetition/SHARED-READOUT.md` 第 3–22、24–49 行。该文件 Git 对象为 `daf784b6b17df3a07918b902fdfd24c1c4cf887a`，SHA-256 为 `00b97b8535c23698c046a30995b23640910d66d244b8b9282bb2fc72cd6e63a6`。下列四个源文件位于 `StructureCompetition/SharedReadout/`，名称位于 `StructureCompetition.SharedReadout`。

- `Model.lean` 的 `Space E` 为环境空间的实线性子空间，`Target W` 是 $W$ 的单位球面。`loss` 取目标到整个允许空间的距离。`width` 先固定从给定集合中选出的 $k$ 元组，再对全部单位目标取最坏的逐目标最小距离，最后才对元组取下确界。允许重复选择。`adaptive` 把选择放入每个目标的误差计算。`width_one_eq` 给出单策略宽度与残差投影算子范数下确界的等式。`adaptive_zero` 的逐点包含前提可由原稿的共同空间假设直接推出。
- `Angles.lean` 的 `product_zero_bound` 证明一元乘积比较。对在参数为 $0$ 时取得非零最大绝对值的 $k$ 个正弦余弦线性组合的乘积，任意正零点离原点至少 $\pi/(2k)$。除以参数为 $0$ 时的非零函数值后，若存在更近零点，就与稍作平移和增幅的 $\cos(kt+\varphi)$ 比较。差函数出现 $k+1$ 个分离的变号区间。把开半圆上的函数写成 $\sin^k t$ 乘 $\cot t$ 的多项式，将得到一个次数至多 $k$ 的非零多项式有 $k+1$ 个不同实根。该论证不要求各根为单根。
- `Zone.lean` 的 `equal_zones` 对任意 $k$ 个单位向量 $v_i$ 给出一个共同单位向量 $x$，使每个 $|\langle v_i,x\rangle|$ 均至少为 $\sin(\pi/(2k))$。先取全部内积非零的点，再用紧性最大化绝对值乘积。若某项过小，在相应大圆上走过 $\arcsin|\langle v_i,x\rangle|$ 即到达零点，与上述分离矛盾。
- `Lower.lean` 的 `supporting_normal` 对任意非零连续实线性算子 $L$ 构造单位向量 $v$，使 $\|L\|\,|\langle v,x\rangle|\le\|Lx\|$ 对所有 $x$ 成立。取单位最大点 $w$，用 $x\mapsto\langle Lw,Lx\rangle$ 的 Riesz 代表并归一化即可。`hard_target` 对固定读出元组给出同一个最坏情形见证，保留每个残差算子的范数。`width_lower`、`width_pos` 再取整个允许族的下确界。下界未假设存在共同前缀、等维或最优菜单。

## 本轮机器检查

Lean 4.37.1，提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。依赖锁 SHA-256 为 `73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4`。检查各依赖提交及跟踪文件状态。按路径升序，逐行记录小写源码 SHA-256、两个空格、从 `StructureCompetition/` 起的相对路径及 LF，四文件清单 SHA-256 为 `1e0b956025b3f7182fc0d33266ed197f23e8749e4bbd6f902e69cae978bd8ec0`。

依次对 `Angles`、`Zone`、`Model`、`Lower` 运行 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 生成本地对象，均无警告。只导入 `StructureCompetition.SharedReadout.Lower` 时 36 个公开具名证明逐一打印公理通过。另用 `import all` 枚举 91 条本地声明，含 78 条定理常量、44 条源码具名证明。`collectAxioms` 与逐项 `#print axioms` 的返回值一致，均限于 `propext`、`Classical.choice`、`Quot.sound` 的子集。执行 `leanchecker -v StructureCompetition.SharedReadout`，明确核对四项导入重放全部完成。

## 边界

此项是证明作者的自检。独立数学审查和独立环境复现需要另记。这里单独证明了下界所需的等宽球带情形，未形式化原稿引述的不等宽球带角度和定理。本批尚未验收式 (1) 的上界、Grassmann 闭包、式 (2) 的首项常数和分布、后续具体多项式构造或跨预算推导。
