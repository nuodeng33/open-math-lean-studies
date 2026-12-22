# 第一章第三关 · 六门以内的次数谱

**所列六个模块的数学语义审计通过。** 对照提交 `53f90cfff7cc298c0101556d4853dc8b110cabbc` 中 `MultiplicationBudget/general-degree/REAL-SPECTRA-67.md` 第 1–64 行和同目录 `TYPICAL-COST.md` 第 36–60 行，及 [RealDegrees 独立审计](REAL_DEGREES_REFEREE.zh.md)。本记录不涉及七门 33–44 次的判定。下述“可出现”只要求存在一个目标，“全覆盖”要求同次每个目标可精确求值，“有内点”和“稠密”使用实系数空间。

## 一、任意域上的单项式逆向构造

[Possible](../Spectra/Possible.lean) 的 `possible_iff` 对每个域 \(K\)、每个 \(m\le6\) 和每个自然数 \(r\) 给出

\[
 \exists p\in K[X],\ \deg p=r,\ c(p)\le m
 \quad\Longleftrightarrow\quad
 r\,2^{6-m}\in\{0,\ldots,28,30,32,33,34,36,40,48,64\}.
\]

次数用 `natDegree`，因此零多项式也按 0 次处理。必要性允许任意中间高次项和相消。先用零乘积补齐 \(m\) 门，再把目标连续平方 \(6-m\) 次，调用 [原模型次数排除](../Legacy4371/MatrixCertificates/MultiplicationDegree.lean) 的 `degree_allowed_at_most_six`。在任何域上，非零乘积的首项不消失。零目标则有次数 0。这个论证也适用于特征二。

充分性单独给出的是 \(X^r\) 的程序。每次只乘两个已有的单项式。`accepts_sound` 通过门定义解释每条加法链，缺少的门用零乘积补齐。\(r=0,1\) 由输入直接提供。由于 \(r\le r\,2^{6-m}\le64\)，有限表没有遗漏更高次数。这个方向不需要无穷域、一般位置或除以域中的整数。

另从输入集合 \(\{0,1\}\) 开始，对严格递增的主元次数列表枚举所有已有两项之和，逐层去重。单项式链可以删去重复主元并按次数排序，旧目标可以追加倍增而仍保留。下表列出在该层留存的目标次数。独立枚举对照 `witness` 的 35 条非空链，检查每个因子可用、预算、目标可读出和全部 \(7\times65\) 个布尔判断。90 个肯定、365 个否定，与六门倍增判据逐个相符。独立枚举用来交叉核实充分性，任意多项式程序的必要性依靠上面的次数排除定理。

| 门数 | 递增列表数 | 可出现的次数 |
|---:|---:|---|
| 0 | 1 | 0–1 |
| 1 | 1 | 0–2 |
| 2 | 2 | 0–4 |
| 3 | 6 | 0–6、8 |
| 4 | 25 | 0–10、12、16 |
| 5 | 135 | 0–18、20、24、32 |
| 6 | 913 | 0–28、30、32、33、34、36、40、48、64 |

以下是复算核心，可在仓库根目录用 Python 3 运行。

```python
import ast
from pathlib import Path
import re

src = Path("Monograph/Spectra/Possible.lean").read_text(encoding="utf-8")
table = {int(k): ast.literal_eval(v)
         for k, v in re.findall(r"^  \| (\d+) => (\[.*\])$", src, re.M)}
allowed = set(range(29)) | {30, 32, 33, 34, 36, 40, 48, 64}
assert set(table) == allowed - {0, 1}
layer = {(0, 1)}
for m in range(7):
    seen = {r for seq in layer for r in seq}
    assert seen == {r for r in range(65) if r * 2**(6-m) in allowed}
    for r in seen:
        chain = table.get(r, [])
        assert len(chain) <= m
        have = {0, 1}
        for i, j in chain:
            assert {i, j} <= have
            have.add(i+j)
        assert r in have
    print(m, len(layer), sorted(seen))
    layer = {t + (i+j,) for t in layer for i in t for j in t if i+j > t[-1]}
```

## 二、逐次构造与逐点最低成本

[Extension](../Spectra/Extension.lean) 中 `Universal` 量化所有同次实多项式，使用固定门长。`pad` 使较少门数也能使用该定义。`one_more` 对目标作一次 `divX` 后恢复常数项。`two_more` 用两次 `divX`，商的次数恰好减少二。它从正预算的原程序抽去首门，在 \(\langle1,X,X^2\rangle\) 上运行余下程序，再乘 \(X^2\) 并恢复线性余项。首门无论是否冗余，产品次数都至多二，故可用这一大空间替换。参见 [after_square](../Legacy4371/MatrixCertificates/Degree32SevenCost.lean#L28-L37)。无须假定原程序曾恰好计算 \(X^2\)。

[Small](../Spectra/Small.lean) 对 0–20 次逐一给出覆盖。8、12、20 次由四倍构造分别取 \(d=2,3,5\)。18 与 19 次从五门 17 次加一门分别增加一与二次，得到六门程序。这里未据此声称五门 18 次的全覆盖。21–28 次由 [Spectrum](../Spectra/Spectrum.lean) 逐次数接入对应证书。30 次由原六门证明得到，29 次由六门 28 次上移一阶，31、32 次由 30 次上移一、二阶。

[Sparse](../Spectra/Sparse.lean) 的五门可出现次数，结合全覆盖给出以下边界。

- 恰为 19、21、22、23、25、26、27、28 次的每一个实多项式都恰需六门。五门内这些次数完全不能出现。
- 20 次和 24 次均有五门单项式见证。不能把上条的“每一个”推广到这两层。24 次仍有一个非空实开集恰需六门。其构造是从非零首项的开集中去掉全部五门精确输出像的闭包。五门代数边界为 20，故该差集非空。对任意落在该差集内的目标，低于六门的程序都会直接使目标属于被去掉的闭包。
- 29、30、31 次逐点最低成本分别为七、六、七，最小稠密预算也分别为七、六、七。前后两个次数由六门完全排除。30 次另用既有的最低成本证明。此处没有假定最低稠密预算随目标次数单调。

## 三、开像、代数关系与稠密性的范围

[Locus](../Spectra/Locus.lean) 的 `HasOpen` 是固定预算下，所有实程序的恰次系数像在 \(\mathbb R^{r+1}\) 中有非空内点。首项非零条件本身定义开集，因而与恰次层上的相对内点一致。`DenseAt` 只要求该层内每一点属于原像集的闭包。`NoIdentity` 排除系数上有理系数的非零多项式恒等关系。三者的量词不可互换。

`open_iff` 和 `identity_free_iff` 都得到 \(r\le28\) 或 \(r=30\) 或 \(r=32\)。必要性由有内点推出无恒等关系，再用六门代数上界与 29、31 次空像。充分性中 32 次必须单独接入 `product20` 的实开像，其他次数由全覆盖给出。由此得到的等价只针对六门的完整分类，不需要一般半代数逆命题。

33、34、36、40、48、64 次有单项式但无内点，也不稠密。32 次有内点，`dense_iff` 和 `universal_iff` 分别保留该次的稠密性、全覆盖问题。它们都没有解决 32 次实稠密性。零次的特殊约定也一致，`exactOutputs` 只取非零常数，`Universal` 还覆盖零本身。

## 四、审查边界与指纹

本次第三关审查六个模块、47 条具名引理和定理。未重做独立第四关编译。六源 SHA-256 按 LF 统一行尾，用含扩展名的纯文件名映射至单文件摘要，排序后紧凑 JSON 再作 SHA-256。

| 对象 | SHA-256 |
|---|---|
| `REAL-SPECTRA-67.md` | `37268ef432661c805ad16c656107666dba601dd41c1cd434eda1be8b63b05cc5` |
| `TYPICAL-COST.md` | `abd915fabe3de1b264cc871449404ccf0f0e99f08cd7008f62ae7bbb75ad5bad` |
| `Extension, Small, Locus, Sparse, Spectrum, Possible` 六源合计 | `447b461157e8dbf0f9f2c78ba503a9a9d74bb3d213cd07907a044dfd1f522f35` |
