# Wires32 独立盲审与复现

**结论**　第四关通过，范围限于 R 的十个源文件及其在 [Wires32](../Wires32/) 的对应陈述。审查者未参与移植。以原始文件和独立算术重建目标，逐文件核对新版代码，再从空的包构建目录重编重放。首次运行在重放时中断，以下数字全部取自重新开始的完整运行。

## 对照的原始命题

R 为 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。用 `git show` 提取 `MatrixFormal/MatrixCertificates/` 中下列十个文件，逐字节比对复现输入，逐一核对 Git blob 和 [审计清单](../Wires32/AUDIT.json)。下表省略扩展名 `.lean`。声明的命名空间前缀为 `MultiplicationBudget`。

| 原始文件 | 具名证明数 | 独立核对的结论 |
|---|---:|---|
| `Degree32FiveCoefficients` | 6 | `Degree32FiveCoefficients.product20_five_coefficients` 在真实六乘法 B 电路中任取五行，首一、32 次、31 行为零。`contracted_discriminant` 与 `product20_discriminant` 所作用的族不同。 |
| `MultiplicationFieldExchange` | 16 | `FieldExchange.field_exchange` 对联合域及其有限扩张给出首一化的特征多项式及交换后次数。`numerator_primitive` 单独证明分子幂的本原性。 |
| `Product24Twins` | 4 | `Product24Twins.common_target` 给出相同目标，`nonreal_operand` 检查第 11 个零基索引的虚部为 \(-6\)。 |
| `Product24TwinModel`、`Product24TwinScale` | 2、2 | 两种实坐标表达、整数原点、扰动坐标、取样节点与缩放恒等式。 |
| `Product24TwinSplit`、`Product24TwinConjugate` | 69、69 | 两个 33 阶导数表与逆表都在模 101 下逐行验证，推出行列式为单位。 |
| `Product24TwinBridge` | 6 | 在 \(i^2=-1\) 时还原有序共轭乘积。另有实分裂式、共同原点目标及 32 次上界。 |
| `Product24TwinOpen` | 9 | 在两原点，任意参数邻域的采样像包含目标的邻域。 |
| `Product24TwinNeighborhood` | 8 | `Product24Twins.both_types_neighborhood` 在同一个 33 维实系数邻域里给出两种表示。分裂坐标满足 \(w_{11}\ne w_{15}\)，共轭实坐标满足 \(b_{15}\ne0\)。 |

移植的实质差异限于导入和可见性、Mathlib 名称、实例绑定、若干证明写法及把零散公理打印集中到审计模块。两组整数表和五行公式未改。邻域定理直接陈述的是 `formCoeffs`，其中共轭分支第五门写作实平方和。与有序复电路的关系另由 `scaled_twist_wire` 给出。这里没有得到第二个实六乘法程序、实纤维的全局数目或次数奇偶性。

## 独立数学复查

对五行取 \(C=X^8+X^3,\ D=(X^4+1)C\)，展开 \(D(C(D+iC+jX^4+k)+mX^4+n)\)。在 \(23,24,15,16,7\) 行依次得到
\[
  6+3i,\quad 1+i+j,\quad 2j+2k,\quad k+m,\quad m+n .
\]
线性部分下三角，行列式为 6。代入 \((6,1,0,0,n)\) 后判别式为 \(36+12n\)，取 \(n=-4\) 得 \(-12\)，故收缩式中的完全平方不能直接外推。依赖报告确认覆盖 `Rank32.wire_computes` 与 `wire_degree`。

函数域部分逐项核对 \(x,h\) 各自超越、\(M=K(x,h)\)、不可约关系 \(P(x,h)=0\)、域塔兼容和 \([L:M]<\infty\)。超越性给出坐标嵌入及两个方向的正次数。高斯引理把关系转为 \(K(x)\) 上的极小多项式，交换变量后得到另一方向。乘法范数经 \(M\) 传递，特征多项式中的指数为 \([L:M]\)，交换后的次数为 \([L:K(h)]\)。检查了次序，未把前者漏作 1。此处没有为某个具体 B 图验证这些域论前提。

[独立复算脚本](recompute_wires32.py) 校验十份原稿 SHA-256，单独进行五行卷积和双图计算。共同目标用 \(-16,\ldots,16\) 的 33 个整数点精确比较 \(16\,T(256x)\)，两侧次数至多 32。导数用模 101 的 33 点拉格朗日插值取线性项，和 Lean 的一阶 jet 计算相互独立。先验检查插值权重在 \(1,e,\ldots,e^{32}\) 上仅取出 \(e\) 的系数。任一方向仿射移动原始权重时，六个寄存器关于 \(e\) 的次数上界依次为 \(0,2,4,6,12,16\)，末读出至多 17。原始坐标 1 固定，坐标 3 和 5 共用扰动。节点为 \(58j\bmod101\)。

| 实参数形式 | 导数与原表 | 左右逆乘积 | 导数行列式模 101 | 逆行列式模 101 |
|---|---|---|---:|---:|
| 分裂 | 1,089 项一致 | 均为单位矩阵 | 97 | 25 |
| 共轭 | 1,089 项一致 | 均为单位矩阵 | 1 | 1 |

从 `both_types_neighborhood` 追踪常量依赖，可达两个 `unit`、实导数与采样表的 `sample_matrix`、整数到实数的 `lift_det`、`scaled_origin_target`、`scaled_homogeneous` 和 `linearSample_injective`。两邻域在同一系数空间相交，使用固定的可逆范德蒙德采样。脚本复查数字，Lean 的内核证明承担证书正确性与原对象的连接。

## 干净复现

复用已经验证且再次比对源码的 `Legacy4371` 核心，核心摘要 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`。本次在单独空目录构建 Wires32，未重建核心和 Mathlib。私有副本使用 `--record` 产生独立报告，之后与仓库中的两份记录逐字节比较，均相同。下列命令可从仓库根只读核对已有记录，`CORE` 指向经核心校验保留的构建目录，`LOCK` 为逐模块重放锁的路径。

```sh
python3 -IB Monograph/Audit/recompute_wires32.py MatrixFormal
python3 -IB Monograph/Wires32/check.py --core-build "$CORE" --originals MatrixFormal --replay-lock "$LOCK"
(cd Monograph/Wires32 && sha256sum *.lean check.py | LC_ALL=C sort -k2 | sha256sum)
```

Lean 4.37.1 提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。单线程逐源 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`，含审计模块共 11 项编译通过，逐项 `leanchecker -v` 重放 11 项。十个数学模块共 868 个互异常量、656 个定理条目和 191 个具名证明。全部常量逐一打印公理并与 `collectAxioms` 结果核对，仅依赖 `propext`、`Classical.choice`、`Quot.sound` 的子集。

| 范围 | SHA-256 |
|---|---|
| 11 个 Lean 文件及 `check.py`，重建前后相同 | `e4da2559f3651185b0e8fcec15373f39322aa7659ab10e7ecc830f7815229914` |
| `AUDIT.json` | `440cf11726753326fc8540710121f6a5361a9aaf10b6abe127ec8b3bd482c051` |
| `DECLARATIONS.tsv` | `324b12b7c5baafa39443d5aa7884eb9e8c389b9c1af806e6ba1d6ce8554dd84a` |
| `recompute_wires32.py` | `b3ce1705eae5dfd7d710d92e6eaa35d3c0aca5a5edd6b43b4167aa59ba6d406e` |
