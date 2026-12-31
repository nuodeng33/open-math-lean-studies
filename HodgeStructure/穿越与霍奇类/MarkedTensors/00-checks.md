# 三组 Lean 复核的起点与边界

**本组没有形式化一般有理霍奇猜想。** 几何对象、有限系数比较、权、Gysin、霍奇群、整格在几何上给出的探针、实际循环的存在性及单值作用均按分篇手证核对。下表中的声明数和回放数只统计相应 Lean 包。若某一步以一组几何性质为前提，Lean 验证的是在这些前提下可以得到的结论。

| 包及逐项日志 | 本地模块 | 公理审计声明 | 证明项依赖路径 | 核验覆盖 |
|---|---:|---:|---:|---|
| [PFBridge](./PFBridge/AUDIT.txt) | 8 | 41 | 23 | [01](./01-bockstein-pfaffian.md) 的整连接消去、代价下降和三角读数抽象；[02](./02-triangle-open.md) 的十二变量模二外代数等式、周期、剪切差和不变提升障碍 |
| [PFIntegral](./PFIntegral/AUDIT.txt) | 9 | 53 | 51 | [04](./04-two-quotients.md) 的两列格、等距和读数；[07](./07-ambient-exponent.md) 的任意阶分母整除及最小公倍数；[09](./09-k3-one-support.md) 与 [10](./10-graph-support.md) 的交换环、模、图像乘法及全六列表；[11](./11-deletion.md) 两条正合列的核传递 |
| [PFSharp](./PFSharp/AUDIT.txt) | 9 | 46 | 45 | [13](./13-all-probes.md) 的八根 Gram 表；[14](./14-independent.md) 的换位图、边和恢复及缺项；[15](./15-exact-swap.md) 与 [16](./16-all-orders.md) 的三槽原始周期和相消；[17](./17-nine-columns.md) 的九列同值、构造及满射；[18](./18-integral-periods.md) 至 [20](./20-weighted-periods.md) 的递推、括号、互补整除及逐层判定 |
| 合计 | 26 | 140 | 119 | 只计表列范围 |

## 一　实际输入在哪里

- [PFLinear](./PFBridge/PFLinear.lean) 在给定对角一、低位消去与下降表达后做任意交换环的三角消元。未形式化全部匹配的几何 Pfaffian 来源。[PFObstruction](./PFBridge/PFObstruction.lean) 对符号形式使用实际模二计算。
- [PFCap](./PFIntegral/PFCap.lean) 证明第 07 份的分母整除关系、统一指数递推，覆盖 $d=1,2$ 两个二十一槽特例。第 12 份不同权重的一般公式为手证。第 07 份的整层左逆、下界见证及几何分块也为手证。[PFHeight](./PFIntegral/PFHeight.lean) 给出具体四列六行矩阵的整数正规形；[PFValuation](./PFIntegral/PFValuation.lean) 由素数幂分解和互素性推得最小升阶。
- [PFGraph](./PFIntegral/PFGraph.lean) 证明平方零生成元上的图像支撑、整提升和周期；[PFDeletion](./PFIntegral/PFDeletion.lean) 在两个给定正合列与相容方块下传递核，几何比较作为输入。
- [PFTransfer](./PFSharp/PFTransfer.lean) 从平方关系、提升关系和曲面点配对抵达所有阶的整相消以及三个常数同值。[PFTriple](./PFSharp/PFTriple.lean) 逐项证三槽周期被极化消去、六种混合读数为 $\pm d$、指定和读数为 $-1$。
- [PFNine](./PFSharp/PFNine.lean) 的结构体列明三种探针及列关系；从这些关系推得两组九列何时相等、哪些落入常数目标与系数满射。行关系和探针由第 17 份手证给出。[PFDiagram](./PFSharp/PFDiagram.lean) 的合并定理实际调用 [PFStar](./PFSharp/PFStar.lean) 的换位图恢复，仍以几何配对给出特定边和及常数表的实现为前提。第 21 份几何单值二择一为手证。

## 二　运行

在每份包所在目录用 Python 3 运行下列命令。包不修改外部源码。三个核验入口彼此独立，顺序运行即可。

```text
python -B verify.py --packages /absolute/path/to/Lean/.lake/packages
```

依赖目录应已有完整的、与脚本所列提交一致的 Lean 构建。核验脚本逐项比对版本与提交，限制 Lean 4.37.1，单线程，用独立临时目录从本包源文件执行 `lean --trust=0 -j1 -DwarningAsError=true`。源码排除占位证明、自定义公理和原生判定等，逐项读取 `#print axioms`，要求无公理或只依赖 `propext`、`Classical.choice`、`Quot.sound` 的子集。依赖路径检查独立运行，随后先回放本包全部模块，再对审计入口执行 `leanchecker --fresh`。外部依赖使用已构建库，未从全部 mathlib 源码重新编译。日志中的路径是**实际证明项之间**的依赖，表中只统计事先指定并检查的路径。

## 三　独立有限复算

以下脚本只用 Python 标准库，需启用断言。它们验证有限部分，不以抽样代替一般证明。

```text
python -B verify_open.py
python -B verify_integral.py
python -B verify_weighted.py
python -B verify_channels.py
```

[第一份](./verify_open.py)核对外代数和小型匹配三角性。[第二份](./verify_integral.py)展开三至九个奇数槽的标点正式和，核对 $q=2,3,4,5$ 及四种权下的左逆、整目标、六列正规形。[第三份](./verify_weighted.py)独立作局部 Smith 消元，在一至八个变量的所有层对比较 1800 次。[第四份](./verify_channels.py)核对三至九个奇数槽的匹配图、三槽符号、至九槽的 Riordan 首项、括号关系、轨道大小与整数计数。
