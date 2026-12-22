# 第一章　34 权重图的精确余数与恰 32 次邻域

原件为 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [MultiplicationBudget/README.md 第 176 行](../../MultiplicationBudget/README.md#what-the-degree-32-jacobian-proves)、[jacobian32.py](../../MultiplicationBudget/jacobian32.py) 及 [sample_check.py](../../MultiplicationBudget/sample_check.py)。本包沿用 [Legacy4371](../Legacy4371/README.zh.md) 中的实际电路和 `1751021eb809241104698ed18dc1e690f37560d5` 中 [Extensions](../Extensions/README.zh.md) 的 34 权重接入，命名空间为 `MultiplicationBudget.Chart.Exact34`。入口见 [Main.lean](Main.lean) 的 `manuscript`、`joint_neighborhood` 和 [Weights.lean](Weights.lean) 的 `local_coverage`。

**结论**　按原件的 33 个活动列，采样 Jacobian 行列式模 101 为 66，Vandermonde 行列式模 101 为 87，单项式系数 Jacobian 行列式模 101 为 53。系数导数在实数上秩为 33。中心的最高次系数为 5，围绕该中心存在全部由恰 32 次多项式组成的开球。即使事先限制所有权重在原样本的任意正半径邻域内，仍可取相应的系数开球。本包不给出开球的数值半径，不涉及全局稠密性。

## 原始点序与列序

六个乘积的枢轴次数为 $2,4,8,12,20,32$。首个四次乘积的右因子固定为 $X^2$。34 个权重中有 26 个因子权重、8 个读出权重。按零起始编号，原件取点为

~~~text
3 4 5 8 3 6 8 8 5 2 5 7 5 8 1 7 5 6 4 2 1 6 5 4 2 6 2 6 4 5 6 1 6 5
~~~

第 29 号是读出乘积 $q_4$ 的权重，固定为 5。第 33 号读出首一的 $q_{32}$，其取值在样本点也恰好是 5，但允许变化。`input_data` 核对原始点和有序活动列 $0,\ldots,28,30,\ldots,33$，`active_injective`、`active_iff` 核对无重复与遗漏位置。`parameters_iff` 证明 33 维偏移量给出的 34 权重恰为 $w_{29}=5$ 的整个仿射切片。

[Chart34](../Extensions/Chart34.lean) 的 `embedded_circuit` 把这张图嵌入 35 权重图 B，固定一项因子权重为零并交换三对因子。本包的取点、列顺序和行列式均在 34 权重的原坐标中计算。35 权重的另一个样本及三张图的余数另见 [Minors](../Minors/README.zh.md)。

## 两条精确计算链

令 $A$ 为按节点 $0,\ldots,32$ 排行的采样导数矩阵，$B$ 为按单项式次数 $0,\ldots,32$ 排行的系数导数矩阵，$V_{ij}=i^j$，列顺序均为上述活动参数。`integralJac` 和 `sampleJac ℤ` 提供 $B,A$ 的整数版本。实行列式的“模 101”通过这些整数提升陈述。

1. [Displacement](Displacement.lean) 在 $\mathbb Z/(101^2)$ 中利用 $e=101$ 满足 $e^2=0$。把一阶对 $(u,d)$ 送到 $u+ed$ 保持加法与乘法。`delta_val` 证明对每个采样点及每一列，扰动后的电路值与原值之差在该环中的最小非负代表恰为 $101(A_{ij}\bmod 101)$。因此先对差取模，再作自然数整除 101，得到 `difference_is_jet` 的矩阵相等。没有在这个环中求 101 的逆元。
2. [Sample](Sample.lean) 使用已核对的 `Chart.amodel` 采样数组。交换第 0 和第 32 行，得到 $PA=LU$。核对每行 33 项乘积后，[Factor](Factor.lean) 的 `swapped_factor` 将一次交换的负号计入。$L$ 的对角全为一，$U$ 的对角乘积模 101 为 35，因此 $\det A\equiv66$。
3. [Integral](Integral.lean) 对每个参数方向，直接在整系数多项式上的一阶对运行原电路。`tangent_degree` 同步控制数值和切向的次数，均不会越过 32。`sample_over_integers` 以完整有限展开证明 $VB=A$。Vandermonde 行列式为 $\prod_{0\le i<j\le32}(j-i)$，`grid_residue` 验证其余数为 87。模 101 中 $36\cdot87=1$，故 $\det B\equiv36\cdot66\equiv53$。
4. [Derivative](Derivative.lean) 将实系数映射 `coeff34` 与实采样映射 `sampleMap` 经可逆的 $V$ 连接，用严格 Fréchet 微分和复合律证明整数矩阵 $B$ 逐项转为实数后就是系数导数。`sampled_matrix` 同样接回采样导数。[Rank](Rank.lean) 的 `real_residues` 同时给出两个实导数行列式的整数提升、乘积关系及准确余数，`coefficient_rank` 得秩 33。

## 缩到恰 32 次并保留同一中心

[Leading](Leading.lean) 将 `poly34` 还原到真正的 34 权重多项式电路。沿六个枢轴逐门证明首一和次数。最后读出中除 $q_{32}$ 外其余每项至多 20 次。因此对每个偏移量 $v$ 都有
$$
 [X^{32}]\operatorname{poly34}(v)=\operatorname{param34}(v)_{33}.
$$
`center_leading` 给出中心值 5。将既有的 `coefficients34_interior` 邻域与 $4<u_{32}<6$ 相交仍包含同一中心，由次数上界和最高项不为零得到 `centered_neighborhood`。`local_coverage` 进一步证明，对任意给定的至多 32 次目标多项式，若其全部 33 个系数落在这个充分小的邻域内，原切片电路就恰好产生该多项式。次数上界不能省略，高于 32 次的项不由这个坐标向量记录。

`map_nhds` 另从本次的非零行列式取得导数满射，应用严格微分的局部映射定理。`joint_neighborhood` 先量化任意 $r>0$，再选 $\varepsilon>0$。对系数开球中每个点，存在一个实现，全部 34 个权重与原样本的逐项差小于 $r$，第 29 号仍严格等于 5，第 33 号在 $(4,6)$ 内。没有声称全局逆唯一。

## 复算与内核验收

在仓库根用 Python 3.10 以上版本可独立运行

~~~sh
python3 -B Monograph/Chart34Exact/chart34.py
python3 -B MultiplicationBudget/jacobian32.py
python3 -B MultiplicationBudget/sample_check.py
~~~

[chart34.py](chart34.py) 以有理整数实现 $\mathbb Z[X,E]/(E^2)$ 的卷积，只舍去 $E^2$ 及更高项，保留 $X$ 的全部幂。分别按系数卷积与模 $101^2$ 的直接标量差分复算 1089 个采样条目。对两个整数矩阵另以 Bareiss 整除消元核对行列式乘积，重建三角因子并逐项比对证书。独立整数复算得到系数行列式为 `638092254807037485905976499493035760888671875000000`。这一十进制展开是脚本复算值。Lean 正式证明对应整数提升、两个精确余数及满秩。

在 Ubuntu 中复跑以下命令。`CORE_BUILD` 指向 [Legacy4371 核心脚本](../Legacy4371/verify.py) 的 `--build-dir` 保留的已核验目录，使用 Lean 4.37.1 与核心固定的 Mathlib。

~~~sh
work=$(mktemp -d)
python3 -B Monograph/Chart34Exact/check.py --core-build "$CORE_BUILD" \
  --research MultiplicationBudget --build-dir "$work/proofs" \
  --report "$work/chart34-declarations.json" \
  --replay-lock "$HOME/mf25-4371/heavy-replay.lock"
~~~

[检查脚本](check.py) 先比较全部核心源码与全部 Extensions 源码的固定指纹。Extensions 的八个 Lean 文件和检查脚本一起计算，SHA-256 为 `1f6ad7af95c526ac9a63fa87418c6719cf5148a5d932feadef5417e76e73bf9f`。源码先规范 CRLF 为 LF，对文件名到小写 SHA-256 的映射按键排序，用紧凑 JSON 的 UTF-8 字节计算总摘要。`--research` 另核对三份研究原件的 Git blob 标识，未携带研究原件的独立包可省略该选项。

复跑在同一个新空目录重建本包实际导入的四个 Extensions 模块 `Chart34`、`MultiplicationRank`、`MultiplicationOpen`、`Neighborhood`，以及本包十个 Lean 模块。全程 `LEAN_NUM_THREADS=1`，每份源码使用 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`。`--replay-lock` 采用父目录已存在的共享锁，分别用于大型编译和每次逐模块 `leanchecker -v`，独占主机可省略此选项。它不重建核心与 Mathlib，不使用预先留下的 Extensions 编译物。

[Audit.lean](Audit.lean) 对本包九个证明模块及四个上游模块的 711 个常量逐一核对 `collectAxioms` 和 `#print axioms`，允许 `propext`、`Classical.choice`、`Quot.sound` 的子集。其中本包 391 个常量、86 个具名证明，上游 320 个常量、79 个具名证明。上游具名证明清单逐行与原审计记录相同。脚本核对研究点、列序、经 Lean 证明的采样矩阵文字数组与独立复算结果。默认检查 [AUDIT.json](AUDIT.json) 及 [DECLARATIONS.tsv](DECLARATIONS.tsv)，维护者使用 `--record` 重新生成快照。
