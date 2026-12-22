# ABC 历史源码清查与迁移

## 固定输入与复算

在仓库根运行 `python Monograph/ABC/inventory.py --check`（Python 3.10 以上，仅标准库与 Git）。去掉 `--check` 可再生三个数据文件。脚本从四棵提交树直接读取对象，不切换工作树，不执行历史代码。浅克隆须先取回以下提交。下表编号与[奇偶审计](B_PARITY_AUDIT.zh.md)共用。

|编号|分支|提交|
|---|---|---|
|AC|research/mf25-ac-real-image-chatgpt|5d1e22d24a15cfa5b03854568dc8e5289ecc464f|
|S|codex/mf25-four-report-synthesis|ebd7f53001554bc0566b20fc881f3adabeaf2797|
|F|formalization/structure-competition-lean|ef46547192ec4ab98e44eccaa0b099f2951e1455|
|R|research/mf25-function-field-abc|084c682fdabdd61b3dacb44b6bfecb195a22f322|

- [inventory.tsv](inventory.tsv) 每行对应 S 的 `MultiplicationBudget/degree32/synthesis/` 下一份源码。AC 有 196 个 Lean 文件，逐一与 S 同路径、同 Git blob。S 新增 95 个，共 291 个，含嵌套的 `inputs/contact/Contact.lean`。F、R 同目录各为零，遍历各自整棵树也未找到同 blob 的 Lean 文件。改名又改写的语义复用仍需审查。
- [inventory.jsonl](inventory.jsonl) 按文件列出精确路径、Git blob、两个历史版本文稿的文件名引用及行号、直接导入、仓内依赖跨四树的对象、词法声明名和行号、源码内公理打印指令与风险命中。以提交加路径和行号查原文，例如 `git show ebd7f530:MultiplicationBudget/degree32/synthesis/ReflectionParityAssembly.lean`。私有声明按源码记，不含编译器的内部前缀。
- [summary.json](summary.json) 汇总四树和原始撤回声明。识别了 1,071 条 theorem（包括私有）和 941 条源码内公理打印指令。去除嵌套注释、字符串、行注释后，脚本列出的敏感词命中为零。这是静态检索，未展开宏，也未遍历内核依赖。打印指令数不能用作公理检查通过数。文件名反向引用只表示文字提到该文件，不能证明数学依赖。覆盖范围仅限 291 个历史文件。

## 依赖与风险处置

|队列|文件数|下一步|
|---|---:|---|
|ported-local|4|已逐一检查 4.37.1 局部声明，继续补上文稿中从电路到引理假设的解释定理。|
|audit-retracted-use|18|13 份历史页首行明确撤回对完整 B 图的排除结论。先审查适用域，逐条证明应用到修正版十一行仍有效。旧等式在限定切片上可继续有用。|
|port-matrix-first|4|AllRayReduction 依赖 MultiplicationFivefold、MultiplicationScaling。DoubleOutlierCube 依赖 Degree32CubicModel。FourRealBranches 依赖 MultiplicationChart。RootPencil 依赖 Degree31BoundaryCube、MultiplicationScaling。五个 MatrixCertificates 对象四树相同，需先隔离迁移 MatrixFormal。|
|port-local-import-first|2|先迁移 GenericPencil，再处理 NonunitThirteenDegree 与 QuarticSexticPencil。|
|locate-prose|5|BalancedConic、QuarticMonomial、QuarticSexticRadius、QuarticWeakAxes、ReflectionFourth 在 S 同目录文稿未找到含扩展名的明确引用。先做逆向文稿定位。|
|pending|258|按证明依赖迁移。B 优先审查第二反射 QuarterRank、QuarterTwist 与无穷项 ReflectionSecondTerminal 等，逐条核对声明、证书和应用。|

## 当前验证边界

源文件在 `StructureCompetition/Lean/MonographABC/`。使用 Lean 4.37.1（6be762c4573d467cf3159beda61a8e74cc269a36），Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf。从 `StructureCompetition/Lean` 在准备好依赖的环境内逐文件重放。

```sh
set -eu
for file in MonographABC/*.lean; do
  lake env lean --trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false "$file"
done
```

|模块|源与实际检查|下一项缺口|
|---|---|---|
|ReflectionFreeRows|S 同名模块，2 条保留位移的消元与平移引理|从一般原门推导四个高行及双向回读。|
|ReflectionRank|S 同名模块，6 条规范变换、微分、核方向和条件矩阵结论|证明所用矩阵由真实微分导出，覆盖所有降秩层。|
|ReflectionRankLift|S 同名模块，3 条由模素数单射或左逆提升的引理。更新矩阵 API。|构造并核验指定整数矩阵及模 101 证书。|
|ReflectionParityAssembly|S 同名模块，3 条条件算术、有限对合及实点计数引理。用 Classical 提供可判定实例，去掉显式 DecidableEq 假设。|将两个反射质量等式和三项偶性应用到真实几何对象。|
|WeightedParity|新写 4 条定理（含 1 条私有求和引理）与 1 个定义。有限对合按 e·f 加权，另给出在双方向次数偶的条件下无穷项同奇偶的充要式。|构造正规位集及其稳定性、权重和分区。|
|OrderedChart|新写 2 条定理和 2 个定义。常数换元和自由低读出纤维等价。|将抽象高低投影实例化为原门，处理守卫和泛型扩张。|
|FreeRowsWitness|新写 3 条定理与 12 个定义。由原始有理电路样例复算系数，见奇偶审计。|未证明该点雅可比正则性或整个泛型纤维结论。|

逐文件核验 23 条定理和 15 个定义，均打印公理，结果限于 propext、Classical.choice、Quot.sound 的子集。尚无全书干净重建、独立数学审计或独立盲审的结论。历史清单中其余 287 个文件没有据此通过迁移验收。
