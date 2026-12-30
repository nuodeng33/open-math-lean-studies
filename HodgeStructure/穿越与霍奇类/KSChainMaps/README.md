# 把平移格的 Čech 乘积提升为链映射

第 611 份在每侧选择十二枚箭头。KSCup 给出显式 Čech 闭元，KSSheets 进一步同时处理每一张法向格平移，并在覆盖上的全纯芽中核验支撑限制。这里把这些闭元变成具体链映射，对每一条两步路线做普通映射复合，并给出同一份相消同伦。

## 齐次条分辨

取一个带分次符号 $P$ 的加法群复形 $(M,d)$，满足 $P^2=1$、$Pd=-dP$。第 $n$ 次取 $\Delta^{n+1}$ 中所有有序格元组为指标的 $M$ 的直和，$\Delta$ 为全平移格。`KSBar.Group` 用有限支撑函数实现这个直和，`atom` 表示生成元。总微分取
$$
 D[s,x]=[s,dx]+\sum_{i=0}^{n}(-1)^i[\widehat s_i,Px].
$$
$n=0$ 时省去第二项，$\widehat s_i$ 表示删掉顶点 $i$。增广只读零次。插入零顶点给出底层复形的收缩。`KSBar.Complex.contraction`、`comparison`、`lifts` 分别给出链同伦、边界判据和闭元提升。插入零顶点无需对格作用等变，增广本身等变。

## 从闭元到链映射

取水平次数 $p$ 的齐次 Čech 表 $F$，垂直次数的奇偶为 $u$。记 $c_p=(-1)^{p(p+1)/2}$。当 $n\ge p$ 时，取
$$
 C_p(F)[s,x]
   =c_p [s_p,\ldots,s_n,\ F(s_0,\ldots,s_p)P^p x].
$$
方括号中最后一项为系数。$n<p$ 时取零。`KSCap.chain` 在生成元上证出
$$
 D C_p(F)-(-1)^{u+p}C_p(F) D
   = C_p(d_{\rm Hom}F)+(-1)^u C_{p+1}(\delta F).
$$
这里 $d_{\rm Hom}F=d_{\rm target}F-(-1)^u Fd_{\rm source}$，$\delta$ 是逐项删顶点的交错和。两侧共同的后半段逐次抵消，分界顶点的符号由 $c_{p+1}/c_p=(-1)^{p+1}$ 决定。

`KSCap.composed` 验算第二张表 $G$ 的水平次数为 $q$ 时，
$$
 C_q(G)C_p(F)=C_{p+q}\bigl((-1)^{(u+p)q}G(s_p,\ldots,s_{p+q})F(s_0,\ldots,s_p)\bigr).
$$
`KSSeries.compose` 和 `KSSplice.binary` 将这个公式在全部分次上相加，同 KSCup 的 `KSDg.full` 逐项对应。

## 在两套实际输入上的结论

`KSShift.physical` 把第 611 份实际一次表的各平移分量带入上述分辨。`KSImplement` 处理每一类移位和法向顺序。`KSJoin.directAll`、`reverseAll` 验证左侧正向、右侧系数对偶反向的每个一次映射满足奇次数链映射等式，且两步组合给出上述精确复合公式。

`KSInflate.synchronized` 从一份归一化的 Čech 原像得到所有覆盖点、格元组、法向标签共用的同伦，系数逐项全纯。`KSReadout.forward`、`backward` 将其用于八组二步比较。在相应的交叉平面上，法方程同时为零，沿局部截面输入并通过增广读出可恢复原本的非零矩阵。由此各复合本身不可能是零同伦。

`KSAction` 一同移动格顶点和系数。`KSFrame` 和 `KSFactors` 检验一次映射、二步复合以及同伦在整张平移表中的等变性。`KSFactors.all` 同时保留 KSSheets 的芽上支撑检验与这些链映射结论。

## 范围

当前在显式覆盖上、逐个平移标签的复形中工作。同一枚箭头的各次项由共同输入确定，给出的同伦也同时适用于所有点。还需将这些标签按源直和、靶乘积组装为解析层上的全局映射，证明沿覆盖下降并和推前、导出对偶及 Yoneda 乘法的约定一致。条分辨的微分、复合与同伦在加法群及分次符号的层面得到证明。这里仍需将它们按整数次数分拆，并在局部全纯函数模中验证。特定点上的非零同伦类本身也不能直接代替导出范畴的非零态射。此处未形式化完整导出范畴解释，也未完成 Fourier 变换、稳定性或代数化。

## 复核

在本目录运行

```console
python -B verify.py --packages /path/to/.lake/packages
```

依赖同级 Nine、KSFull、KSSpectral、KSMotion、KSEnergy、KSTorus、KSTheta、KSSigma、KSOuter、KSHeight、KSTower、KSTag、KSLocal、KSJoint、KSCover、KSCup 和 KSSheets。Lean 4.37.1，逐项 `-j1 --trust=0 -DwarningAsError=true` 重编 620 个本地模块，检查 369 个声明的公理在标准三公理内，核验 500 条证明路径和本地导入闭包，最后 `leanchecker --fresh KSFullChainmapsAudit`。
