# 第一章独立复核 · 首一 16 次参数图与偶 32 次多项式

**独立复核通过。** 复核对象是 `1751021eb809241104698ed18dc1e690f37560d5` 的 `Monograph/EvenAnchor`，目录树 `6d13494138f7f9939db6a29202ed93852a1842e1`。依据研究快照 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 中的 [degree30/manuscript.tex 第 169–220 行](../../MultiplicationBudget/degree30/manuscript.tex#L169-L220)，先写出独立整数复算，再看被审证明与证书。两次提交中的原稿 Git blob 同为 `8aca62aba18b2c6c24008ea14ceebf4898040062`。

## 一、参数化与五次乘积

原稿固定 \(C,D\) 分别为首一四次、六次多项式，\(B,E\) 次数至多二。输出
\[
G=D\{C(D+B)+E\}+256 .
\]
在原稿指定点，四个多项式的升幂系数如下。

| 多项式 | 系数 |
|---|---|
| \(C=(y^2+2y+2)^2\) | \(4,8,8,4,1\) |
| \(D=(y^4-4)(y^2-2y+2)\) | \(-8,8,-4,0,2,-2,1\) |
| \(B=0\) | \(0,0,0\) |
| \(E=32(y^2+2y+2)\) | \(64,64,32\) |

直接卷积重算得到 \(CD+E=(y^8+16)(y^2+2y+2)\) 和 \(G=y^{16}\)。[Columns](../EvenAnchor/Columns.lean) 的 `origin_product` 和 `anchor` 对应这两式。按表中顺序在各块从低次起独立取偏移量，省略两个恒定为 1 的最高系数，共 \(4+6+3+3=16\) 个实变量。[Forms](../EvenAnchor/Forms.lean) 的四个展开式给出了逐槽对应。`value_degree` 保证对每个偏移量，输出均恰为首一 16 次多项式。

复核 [Program](../EvenAnchor/Program.lean) 时将任意首一 \(C,D\) 的低次系数分别记为 \(c_i,d_i\)。令 \(a=d_5-c_3\)、\(b=d_4-c_2-c_3a\)、\(u=d_3-c_1-c_2a-c_3b\)。则 \(D-(C+uy)(y^2+ay+b)\) 的六、五、四、三次项依次消掉，余下三项分别由 `rem2`、`rem1`、`rem0` 提供。这里 \(u\) 即原稿四次除法余式的三次项系数。`gate_two`、`gate_three` 对所有实偏移量成立。

五次乘积依次生成 \(y^2\)、\(y^2(y^2+c_3y)\)、\((C+uy)(y^2+ay+b)\)、\(C(D+B)\) 和 \(D\{C(D+B)+E\}\)。其余项是已有寄存器的实线性组合。`encode_eq` 将这 16 个偏移量送入 [原 17 权重导线](../Legacy4371/MatrixCertificates/Degree32EvenProgram.lean)，末权重恒为 1，`value_program` 因而得到五次乘积的程序上界。

## 二、16 行与 16 列的独立检查

[Variations](../EvenAnchor/Variations.lean) 的 `Jets` 对每个系数要求存在严格 Fréchet 导数并在各标准基上给出列值。`Jets.mul` 通过系数卷积验证乘积法则。`derivative_columns` 的行号为 0 至 15，列按上述四块排列，分别是
\[
 y^iD^2,\qquad y^i(2CD+E),\qquad y^i CD,\qquad y^iD .
\]
这是首一系数图上的导数。每次只让一个参数变化，\(G\) 对该参数至多二次，所以在 \(+1,-1\) 处的中心差分恰等于导数。独立脚本对每列执行了该检查，同时核对 16 次系数的变化恒为零。

逐项核对 [Entries](../EvenAnchor/Entries.lean) 中 `q0` 至 `q3` 的所有整数系数以及 `entry` 的下标偏移。由上述中心差分得到的系数矩阵经精确有理消元得
\[
 \det J=-70\,368\,744\,177\,664=-2^{46}\equiv19\pmod{101}.
\]
再读取 [Determinant](../EvenAnchor/Determinant.lean) 的八个换位和两个有理三角表。按零起始编号，最终行顺序为 \(0,1,2,3,8,9,10,11,12,13,6,7,4,14,15,5\)，符号为正。下三角对角线全为 1，三角外条目全为 0，256 个乘积条目逐个等于对应置换行。上三角对角线乘积与独立消元结果相同。`integral_det`、`residue_det` 和 `manuscript_det` 在整数、模 101、实导数三个层次给出相应等式。

## 三、从局部像到全次数论断

[Coverage](../EvenAnchor/Coverage.lean) 的 `neighbourhood` 从严格可微和非零行列式推出低 16 个系数的像包含零点邻域。若实多项式 \(p\) 恰为 16 次、首项系数为 \(L\)，则 \(L\ne0\)。对每个充分小的正 \(t\)，\(t^{16}p(y/t)/L\) 首项系数为 1，低次系数为 \(p_i t^{16-i}/L\)。`scaled_in_chart` 得到的是整个多项式的等式，覆盖所有充分小的正尺度。首项系数 \(L\) 可以为负。

`five_products` 将输入改成 \(ty\)，再将输出乘 \(L/t^{16}\) 得到原多项式。`six_products` 先算 \(X^2\) 再代入。`six_products_even` 对恰为 32 次且全部奇次项消失的多项式，用 `contract 2` 和展开系数公式构造恰为 16 次的 \(q\)，使 \(p=q(X^2)\)。结论覆盖原稿声称的两类实多项式。程序长度给出乘积次数上界，未断言最小值或对任意非偶 32 次多项式的覆盖。

## 四、复核记录

| 输入或清单 | SHA-256 |
|---|---|
| `manuscript.tex` | `d39714c6fa57a4dc9b186f4ea0ef09c668d3826b269658ca7db86075720d4d67` |
| [独立脚本](recompute_even_anchor.py) | `5e08487f10411be1539dd7f3de35bfe795b45181a50dfc092049b54bbe938a51` |
| 16 行整数矩阵的紧凑 JSON | `1806127f21bf4b3c1af66b0bcf5ddddb21dc8b2cabc07dc4692afd8e7bbe4855` |
| [检查程序](../verify_package.py) | `cfa69953ae9ff097e8a5b1a554ccb7d600c2108a5a9291d78938f9bd61ee15d3` |
| [审计清单](../EvenAnchor/AUDIT.json) | `06a5533dc7d815a88d4874b86870010424d471403c835fa05ab798af8afebdcf` |
| [声明表](../EvenAnchor/DECLARATIONS.tsv) | `edcaac58f05abc5a2d3e6e543f16853c85f1a4a6857b12b858c91eca58134b7b` |

在含两次提交的检出中运行 `python3 -IB Monograph/Audit/recompute_even_anchor.py`。使用 Git 与 Python 3.12.14 的标准库复算通过。另在内存中分别改变 `q0` 的常数项、一个换位、一项下三角分数和最后一个上三角对角项的符号，四种变更都被检测到。

### 清洁重建

在 `1751021eb809241104698ed18dc1e690f37560d5` 归档 `Monograph/Histories`、`Monograph/EvenAnchor`、`Monograph/Extensions`、`Monograph/verify_package.py` 与 `Monograph/Legacy4371`。归档 SHA-256 为 `078b5171c05b51f60f6d1ae66a87071ebc43edb4d79e47558bb32a2ffe362c6b`。对照 Git 对象验证归档内文件。复用独立构建的公共核心，在 `/home/nuodeng/mf25-4371/blind-p1.CcQK1Jdl/core` 建立专用副本。按 `Legacy4371/verify.py` 的核心边界，根目录与 `MatrixCertificates` 下合计 128 个 Lean 源文件，另有四个配置和验证文件。`Connections` 属于独立包，本次没有导入。核心源码及配置的摘要为 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`，384 个 `.olean`、`.olean.private`、`.olean.server` 分片的摘要为 `c2b195898b044ea8186e93cf9440c62109699d918a165c7dbd6856e7a0f3ca8a`。两项均以相对路径到文件 SHA-256 的映射按键排序，以无额外空白的 JSON 再作 SHA-256，重建前后相同。

使用 Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36` 和 mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。`lake-manifest.json` 的 SHA-256 为 `73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4`。以下命令在归档根目录运行，`CORE` 指向上述副本，`d` 用于保存本次输出。只比较冻结清单，不写回。

```bash
export LEAN_NUM_THREADS=1 GIT_OPTIONAL_LOCKS=0
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
core="$CORE"
d=$(mktemp -d)
python3 -B Monograph/verify_package.py EvenAnchor --core-build "$core" --build-dir "$d/EvenAnchor-build" --report "$d/EvenAnchor.rows.json"
```

在空白证明目录重新编译全部 8 个模块，使用 `--trust=0`、`-DwarningAsError=true`、`-DautoImplicit=false`、`-DrelaxedAutoImplicit=false`，无警告。逐个调用 `leanchecker -v` 按导入重放，重放清单覆盖全部 8 个模块。`#print axioms` 与程序收集的依赖逐名吻合。审计覆盖 171 条本地声明，含 129 个 theorem 条目及编译器生成项。其中 134 条使用三项标准公理，26 条只用 `propext`，另 11 条无公理依赖。 公理并集为 `propext`、`Classical.choice`、`Quot.sound`。未发现 `sorry`、`admit`、`native_decide` 或自定义公理。

`AUDIT.json` 和 `DECLARATIONS.tsv` 均与冻结版逐字节一致。另从单独保存的逐项依赖记录重查模块归属、声明唯一性、源码位置和直接依赖，独立重建的 53 条具名证明表再次吻合。`EvenAnchor.rows.json` 的 SHA-256 为 `2a4339c5c9e1726fa4dd2ec9a47d55eb891c6a8de1c6a0b6f79725a8e7e75f3e`。
