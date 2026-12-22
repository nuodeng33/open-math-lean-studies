# 01-SPEC · 六乘以下的次数谱与实开像

依据版本 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [Which degrees can occur](../../MultiplicationBudget/README.md#L168-L172) 及提交 `53f90cfff7cc298c0101556d4853dc8b110cabbc` 的 [REAL-SPECTRA-67 §§1–2](https://github.com/nuodeng33/open-math-lean-studies/blob/53f90cfff7cc298c0101556d4853dc8b110cabbc/MultiplicationBudget/general-degree/REAL-SPECTRA-67.md)。统一入口 `import Spectra.Spectrum`，命名空间 `MultiplicationBudget.Spectra`。起点为 1、X，线性组合免费，不限制中间次数。零多项式的自然次数取 0。

## 可出现的次数

[Possible](Possible.lean) 的 `possible_iff` 对任意域及每个 m≤6 给出充要条件。能以至多 m 次乘法产生某个恰 r 次多项式，等价于 $2^{6-m}r$ 位于六门允许表。必要性来自把输出再平方 $6-m$ 次，接到固定核心对升次和抵消的穷尽论证。充分性用加法链直接产生单项式 $X^r$。内核对七种预算和 65 个候选次数逐一检验充分性，另排除次数超界。

|预算|可出现的次数|
|---:|---|
|0|0–1|
|1|0–2|
|2|0–4|
|3|0–6，8|
|4|0–10，12，16|
|5|0–18，20，24，32|
|6|0–28，30，32，33，34，36，40，48，64|

## 六门的实系数问题

[Spectrum](Spectrum.lean) 把存在单个输出、覆盖整个次数层、非空欧氏内点和同次欧氏稠密逐一定义和证明。令最高系数非零，在全部 $r+1$ 个实系数上判断。

|次数|精确覆盖整层|有实开像|同次稠密|
|---|---|---|---|
|0–28，30|是|是|是|
|29，31|没有输出|否|否|
|32|保留未决|是|保留未决|
|大于 32|否|否|否|

- `through_twenty_eight`、`thirty_or_less`、`universal_iff` 组合 [11 张图](../RealDegrees/README.zh.md)、四倍次数构造、30 次证书及 [Extension](Extension.lean) 的移位。只对已全覆盖的确定次数作一次或二次升移。二次升移对正预算证明第一门可换为 $X^2$，没有假设可达次数向下封闭。
- `exact_nonempty_iff` 和 `exact_iff_power` 对应第一张表。`open_iff` 和 `identity_free_iff` 在六门模型下给出相同的次数集合，后者指不存在非零有理多项式恒等式。`dense_iff` 仅在 32 次保留未知布尔项。[Locus](Locus.lean) 的 `empty_29_31`、`hasOpen_32` 和既有高次输出的有理代数障碍提供边界。
- `minimum_29`、`minimum_30` 和 `minimum_31` 分别给出每个目标的最小成本 7、6、7。`dense_minima` 对三个稠密预算给出同一序列。`six_pointwise` 给出 19 次及 21–28 次中除 24 次以外每个目标的最小成本 6。24 次有五乘单项式。[Sparse](Sparse.lean) 的 `high_open` 表明 20 次以上若有六门全覆盖，就有一块非空开集与五门同次像的闭包不交，其中每个目标最小成本恰六。

## 重现

使用 [Legacy4371](../Legacy4371/README.zh.md) 验证后的核心构建目录，Lean 4.37.1 和固定 Mathlib。从仓库根运行

~~~sh
work=$(mktemp -d)
python3 -IB Monograph/Spectra/check.py --core-build "$CORE_BUILD" \
    --build-dir "$work/objects" --report "$work/records.json"
~~~

[检查器](check.py) 核对固定源码摘要，在空目录重建并逐项重放 11 个 Connections、15 个 RealDegrees 和本包 7 个模块。`--trust=0`，公理核对限于 `propext`、`Classical.choice`、`Quot.sound` 的子集。本包 [90 个本地常量](AUDIT.json) 与 [47 条具名证明](DECLARATIONS.tsv) 的验证范围另见[第三关数学审查](../Audit/SPECTRA_REFEREE.zh.md)与[第四关盲审](../Audit/SPECTRA_BLIND.zh.md)。只讨论本页列明的次数，七门以上完整表另行处理。
