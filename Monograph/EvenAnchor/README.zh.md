# 偶次构造的原稿雅可比与五乘法程序

**01-16-J。** 对应研究版本 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [degree30/manuscript.tex 第 169–221 行](../../MultiplicationBudget/degree30/manuscript.tex#L169-L221)。所有声明均在 `MultiplicationBudget.Even32.Manuscript`。这条证明保留原稿的 16 个独立单项式系数。此前 [17 维构造](../Legacy4371/MatrixCertificates/Degree32EvenResult.lean) 用门权重和输出尺度，采样矩阵的行列式与本稿子式的数值不同。

设 $C,D$ 首一，次数分别为 4、6，$B,E$ 次数至多 2。输出为 $G=D(C(D+B)+E)+256$。基点取 $C=(X^2+2X+2)^2$，$D=(X^4-4)(X^2-2X+2)$，$B=0$，$E=32(X^2+2X+2)$。以 16 维向量分别扰动 C 的低四项、D 的低六项、B 和 E 各三项。每组按次数升序。

|步骤|Lean 声明和结论|
|---|---|
|导数|[Variations](Variations.lean) 的 `Jets.mul` 对每一行用有限卷积的乘积法则。[Columns](Columns.lean) 的 `anchor` 给出基点输出 $X^{16}$。`derivative_columns` 给出 0 至 15 行实际严格 Fréchet 导数，四组列依次为 $D^2,2CD+E,CD,D$ 乘相应单项式。|
|整数子式|[Entries](Entries.lean) 的 `columns_matrix` 逐项核对整数矩阵的实数像。[Determinant](Determinant.lean) 对全部 16 行核对有理三角分解及八次换行的符号。`integral_det`、`residue_det`、`manuscript_det` 分别给出整数 $-2^{46}$、模 101 的 19 和原实导数行列式。|
|实际程序|[Forms](Forms.lean) 的 `value_degree` 证明输出对全部参数首一且恰为 16 次。[Program](Program.lean) 的 `gate_three` 先匹配 D 的五、四次系数，再把三次余项移入首因子，修正后只需二次以下读出。`encode_eq` 将任意 16 个参数编译成已验证的真实门权重，`value_program` 接到五次乘法。|
|覆盖|[Coverage](Coverage.lean) 的 `neighbourhood` 从本子式得到首一系数空间内的开邻域。`scaled_in_chart` 对每个恰 16 次多项式及所有充分小的正尺度成立。`five_products` 逆缩放覆盖任意非零实首项。`six_products_even` 以所有奇次系数为零的原条件证明 32 次上界。|

这里的五次、六次都是上界。没有断言每个实例的最少乘法数相等。

## 复算

```sh
cd Monograph/Legacy4371
lake exe cache get
python3 -B verify.py --build-dir .lake/clean-core
python3 -B ../verify_package.py EvenAnchor --core-build .lake/clean-core
```

已有完整受检核心时可直接执行末行。省略 `--core-build` 会从空目录重建核心。[通用验证器](../verify_package.py) 重新核对核心清单与固定依赖，逐源以 `--trust=0` 编译，在每个模块的导入环境中调用 LeanChecker 重放。[结果](AUDIT.json) 包含 8 个模块、171 个本地常量。逐项比较 `#print axioms` 与收集结果，公理均在三项标准公理内。详见 [53 条具名证明](DECLARATIONS.tsv)。独立复审另记。
