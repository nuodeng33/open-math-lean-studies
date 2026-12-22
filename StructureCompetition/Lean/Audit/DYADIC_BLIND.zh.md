# 第八章独立复核 · 二进制细分判定根式和的符号

**第四关通过。** 先在研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 读取 [CUBIC-MENUS §3](../../CUBIC-MENUS.md#L153-L186) 和 [cubic_menu.py](../../cubic_menu.py#L17-L49)，独立确定平方类、清分母及精确零判定的要求，再核对实现和证明。受审版本为 `5724419ef36ddee99101f28565c6d5fe52ca4f82:StructureCompetition/Lean`。其归档包含 323 个文件，逐文件核对 Git 对象。正式提交 `637931980274b784e496aea97898426892280756` 只在该目录变更了四份审计材料，本次受检源码与程序完全相同。

## 一、独立数学检查

给定有限个 \(c_i\in\mathbb Q\)、正整数 \(r_i\)，目标是 \(\sum_i c_i\sqrt{r_i}\) 的三值符号。对已选代表 \(v>0\)，\(\sqrt r/\sqrt v\) 为有理数当且仅当 \(vr\) 是整数平方。若 \(k^2=vr\)，应把 \(c\sqrt r\) 变成 \((ck/v)\sqrt v\)。代表第一次出现时固定，系数归零后仍可继续接收同类项。

为检查平方类独立性，把所有被开方数分解为平方乘无平方因子的正整数。按涉及的素数依次扩大域。若下一素根已在旧域中，旧域的每个独立变号必把它送到本身或相反数。展开为旧素根子集乘积的线性组合，每个非零项必须有完全一致的变号模式。不同子集在某个素根上变号不同，故只能剩一项。平方后与新素数的奇偶赋值矛盾。于是新扩张次数为二，旧变号可延拓且有新的独立变号。归纳可知不同无平方因子的根在有理数上独立。这个证明不要求给定的根本身能逐个独立变号，特别适用于同时含 \(\sqrt2,\sqrt3,\sqrt6\) 的输入。

若各类合并后的系数全部为零，应立即返回相等。否则取最小公分母 \(D>0\)，得到非零整数系数根式和 \(s\)。令 \(b=16\cdot2^j\)，\(d=2^b\)。对 \(a=\lfloor\sqrt{d^2r}\rfloor\)，\(e=\mathbf 1_{a^2\ne d^2r}\)，确有 \(a\le d\sqrt r\le a+e\)。乘以负系数时交换端点，故总区间满足

\[
 L\le ds\le H,\qquad H-L\le\sum_i |Dc_i|.
\]

右边的 \(c_i\) 是合并后的系数。只要 \(d|s|\) 大于这一固定宽度，区间即严格离开零。若 \(L=0\) 或 \(H=0\)，不可直接判定符号。非零情形最终必通过严格判断。原算法无需计算非零根式的代数分离界。

## 二、逐项核对 Lean 语义

- [SquareClasses](../StructureCompetition/CubicArithmetic/SquareClasses.lean) 对有理数代数闭包中的非零根 \(x\) 取 \(g\mapsto g(x)/x\)。因该商只取 \(\pm1\)，它是群特征。两个特征相等意味着两根之比被所有自同构固定，从而属于有理数。再用不同特征的线性无关性推出根式独立。[IntegerRoots](../StructureCompetition/CubicArithmetic/IntegerRoots.lean) 将正实根通过复数嵌入该代数闭包，完成整数平方检验和实根结论间的转换。
- [Grouping](../StructureCompetition/CubicArithmetic/Grouping.lean) 同时证明代表的正性、平方类互异和合并前后实值不变。`zero_iff` 对列表位置编号，故保留系数为零的旧代表也有效。原 Python 对正整数根保证这一语义。Lean 额外跳过被开方数为零的项，供后续纯常数项使用。
- [Clear](../StructureCompetition/CubicArithmetic/Clear.lean) 的 `whole_correct` 要求分母整除，`divides` 用最小公倍数提供该条件。清分后实值乘以一个严格正整数。`prepare_nonzero` 在进入循环前即已排除相消。
- [GridBounds](../StructureCompetition/CubicArithmetic/GridBounds.lean) 区别平方与非平方，正负系数使用不同的端点。[DyadicLoop](../StructureCompetition/CubicArithmetic/DyadicLoop.lean) 证明左移 \(2b\) 与乘 \(d^2\) 相同。递归度量为已有的最终分离下标减去当前轮数，进入下一轮的两条否定条件强制该度量严格下降。最终分离下标仅用于终止证明。运行时不需要计算该下标。
- [RadicalSign](../StructureCompetition/CubicArithmetic/RadicalSign.lean) 的 `sign_correct`、`sign_zero`、`sign_pos`、`sign_neg` 覆盖三种结果。[DyadicOracle](../StructureCompetition/CubicArithmetic/DyadicOracle.lean) 将常数项写为系数乘 \(\sqrt1\)，在逐步、绑定、单边和双边四种比较中验证同一测试。`same_solve` 给出完整输出相等。`dyadic_game` 对 \(n\ge1,j\ge1,t\in\{1,2\},b=2a^3>0,w\ge0\) 及介于球面和闭单位球之间的紧集建立实际菜单最优性。零容差走整数覆盖分支。
- [Driver](../StructureCompetition/CubicArithmetic/Driver.lean) 先解析可选的 `--dyadic`，再判断 `--audit` 或 `--batch`。类型化输入后的数学证明与命令行解析区分处理。此次以实际标准输入检查两种入口，未将文本解析声称为形式化定理。

## 三、独立精确复算

[复算脚本](recompute_dyadic.py) 逐个消去素根。将和写成 \(A+\sqrt pB\)，若两项异号，就比较 \(\operatorname{sgn}(A)\operatorname{sgn}(A^2-pB^2)\)。新表达式不再含 \(p\)。用无平方因子作字典键，乘法用最大公因数提取平方。参考符号完全由这一有限递归计算。另追踪首次出现的代表、精确公分母、清分后整数项和逐级区间。运行 `python3 -IB Audit/recompute_dyadic.py --lean`，用临时 Lean 入口直接调用公开算法，并逐行核对上述数据和最终符号。

| 用例 | 结果 |
|---|---:|
| `recompute_dyadic.py` 提交版，删除末行空行 | `f2e70b13ece597f26ca731d249300e92019498a5d7ad1965a7962ce06922da22` |
| 独立根式输入 | 6356 |
| 负、零、正 | 1983、2354、2019 |
| 非零时在 16 位分离 | 3988 |
| 在 32、64、128、256 位分离 | 各 2 |
| 在 512、1024 位分离 | 4、2 |

精度分布由独立脚本对原细分规则计算。测试含空列表、同类相消后重新使用原代表、六类系数组合、随机混合分母与逆序，以及 Pell 方程 \(x^2-2y^2=\pm1\) 产生的近相消项。所有行的独立符号、原 Python 结果及 Lean 结果完全一致。独立脚本的有限精度列表只供这组测试，受审算法的终止性对所有输入成立。

另运行 `python3 -IB check_cubic_lean.py`。递归平方和二进制细分两种 Lean 入口、原 Python 菜单及 [check_cubic.py](../../check_cubic.py) 的小规模穷举证据一致。共 600 组游戏、5100 个端点、27800 条边、1200 个预算边界。对 \(n=9,t=2,b=1/11\) 的边 \((0,5)\)，按 \(14/33,14/33-10^{-18},14/33+10^{-18}\) 的顺序返回 `1,0,1`。原稿 \(4000,2,1/64,1/100\) 返回 `448 984 1552 2132 2709 3266 3777`。

## 四、清洁重建及范围

从空目录解包，使用 Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`、mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。按 `lake-manifest.json` 逐项检查外部依赖版本和已跟踪文件状态，仅共用已有外部依赖。以 `Audit.AxiomsCubicArithmetic` 和 `StructureCompetition.CubicArithmetic.Driver` 为根，按导入顺序取本地闭包，自空输出目录编译全部 95 个模块。全程 `LEAN_NUM_THREADS=1`，无警告。编译命令如下，`src` 与 `out` 分别为模块相对路径和 `.lake/build/lib/lean` 下对应的对象路径。

```bash
export LEAN_NUM_THREADS=1
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean --trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$out" "$src"
```

按 [verify.py](../verify.py) 的 `namespaced_targets` 再生成公理检查清单并比对，76 个公开定理全部一致。71 个使用标准三项，4 个仅用 `propext`，1 个仅用 `propext` 和 `Quot.sound`。另以 `inspect_environment` 覆盖私有和自动生成项，以 `replay_modules([name], lock, 1)` 逐个调用 `LeanChecker.replayFromImports`。先检验直接的 16 个模块，再补齐 79 个上游模块。核对每份源和三个对象分片，95 份成功重放记录与环境中的本地模块名集合完全一致。未发现 `sorry`、`admit`、`native_decide` 或自定义公理。

| 范围 | 模块数 | 声明数 | theorem 条目 |
|---|---:|---:|---:|
| CubicArithmetic 目录、导出及公理检查 | 16 | 426 | 242 |
| 上述两个根的完整本地导入闭包 | 95 | 3116 | 2497 |

清单摘要用相对于 `StructureCompetition/Lean` 的路径映射到源码 SHA-256，按键排序后紧凑 JSON 再作 SHA-256。102 文件含 95 个 Lean 文件、`lakefile.toml`、`lean-toolchain`、`lake-manifest.json`、`verify.py`、`check_cubic_lean.py`、`../cubic_menu.py` 和 `../check_cubic.py`。重放摘要按模块名字典序逐行写入 LF。

| 对象 | SHA-256 |
|---|---|
| 冻结归档 | `cc715c5d520f30b8488850466e05e74e6aad8aba6c24d9f3bfaa63b8c1cff778` |
| `CUBIC-MENUS.md` | `ccd98dcf057959ab242d268211014ad74663fbaad63176cb47e987a5d60c0aba` |
| `cubic_menu.py` | `76f53273386db2f8b4f7affd572f4f37ccb2360b1cd6a3366b6b69a3bf4e11ac` |
| `check_cubic.py` | `3db0c6d660711bf55ab38ded83a7fab66cb5822d3dedd964299bd561ea1a24b8` |
| `lake-manifest.json` | `73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4` |
| 102 文件清单 | `81942aded88be146dbd7c654efd93711eda882bbd15a449a3cda216e316bdc88` |
| 16 文件直接清单 | `43042a733b7121127c6f3d67a6a9ec6a638a6b449d66aedf9db1d7625e26b102` |
| 95 个重放模块 | `3870941254481cddc1fec89fccee30914f2c795798be70dd91b2b86c0f21e712` |
| `check_cubic_lean.py` | `9990f7d09b2f6ef09b15fd8057188ee84ac7abf847486eb9ac145ff2df5c9d1c` |
| 菜单测试输出 | `a0a449d169eae143fd94daee30feab0a45b91eb3bdae77d3949dcb746f16f3dc` |
| `recompute_dyadic.py` 原复核版 | `92005719f8366568cfa3bd764af37cf527ca3219d1b8ca7cffc8192b87bfe89b` |
| 独立根式输入 | `0a66d353c16ec5a8dee46b856e5c92bf7341c1c0f82b9e4fd5145b5ba95f53db` |
| 独立根式预期与 Lean 输出 | `77dc535d87061acabad4f394af94b944df819616e8f339a97586c636b36cd830` |
