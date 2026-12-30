# 符号共轭、最小修正与两边同时配齐

随 [DicksonSupport 第 5 份](../DicksonSupport/05-依赖的符号也能支持全部幂.md)的 Lean 组合核。这里没有将曲线支撑、Hodge 群分解或 Kuga–Satake 同构作为公理加入，也未形式化这些代数几何命题。

## 数学输入

用加法记任意群 $N$，取有限族同态 $\chi_i:N\to\mathbb F_2$。$\chi_i(n)=1$ 表示负号。一个目标符号表为 $t:I\to\mathbb F_2$，正整数权 $w_i$ 是相应非零系数的绝对值。定义
$$
  R(n)=\sum_i w_i(-1)^{\chi_i(n)+t_i},\qquad
       B=\sum_i w_i .
$$
称一个有限子集 $S$ 为闭合，当且仅当 $|S|$ 为偶数且 $\sum_{i\in S}\chi_i=0$。代码中偶数条件是 $\sum_{i\in S}1=0$ 于 $\mathbb F_2$。

* [Boundary](./OrbitSigns/Boundary.lean) 的 `test_iff` 用任意群上的二次特征像加一条全反号方向，并对未命中向量直接取分离泛函。每个有限二元坐标空间的线性泛函是某个子集上的求和。
* [Weight](./OrbitSigns/Weight.lean) 的 `signed_criterion` 给出 $\max_n|R(n)|=B$ 当且仅当每个闭合 $S$ 上 $\sum_{i\in S}t_i=0$。
* [Sharp](./OrbitSigns/Sharp.lean) 证明全体目标都能达到满值当且仅当没有非空闭合子集。存在非空闭合子集时，可以只反转其中一枚符号而使全一权最大值恰为 $B-2$。还证明有限次数以下的充分条件，以及三个以内不同特征无条件成立。
* [Correction](./OrbitSigns/Correction.lean) 允许任意多条相依关系。定义修正 $e$ 为满足所有闭合 $S$ 上 $\sum_{i\in S}e_i=\sum_{i\in S}t_i$ 的二元表。证明存在成本最小者，且精确地有
$$
       \max_n |R(n)|= B-2\min_e\sum_{i:e_i=1} w_i .
$$
* [Matching](./OrbitSigns/Matching.lean) 有两个独立的群和两份不同的权与标签。给定两侧附加的固定长度，假定原总长度同奇偶，证明两侧都能以成对添加的方式达到共同的实际最大层数，当且仅当至少一份原总长度最大的表满足全部闭合符号条件。两侧最多各三个不同特征时，无需另加相依假设。

## 核验边界

使用 Lean 4.37.1，`python verify.py --packages PATH`，其中 PATH 为含固定 mathlib 与全部配套依赖的 Lake 包目录。脚本核对依赖提交号，在新的临时目录逐模块编译，开关为 `--trust=0 -j1 -DwarningAsError=true`。审计所有本地定义与定理的公理依赖，只允许 `propext`、`Classical.choice`、`Quot.sound`。另将 [PATHS.txt](./PATHS.txt) 作为独立观察程序读取实际证明项，之后作局部模块回放及 `leanchecker --fresh OrbitSigns.Audit`。观察程序没有被定理导入。Windows 本机可选环境变量 `ORBIT_SIGNS_LOCAL_GUARD=1`，令每次重编或回放前核对物理和提交上限余量。
