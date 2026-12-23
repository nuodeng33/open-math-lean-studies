# 第六章　56 次的 32 份系数秩证书

依据研究树 [EIGHT-FLAGS §5](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/general-degree/EIGHT-FLAGS.md) 的八次乘法参数图，另对照 [PREFIX-56 §1](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/general-degree/PREFIX-56.md) 及 [LOW-NORMAL-SELECTION §2](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/general-degree/LOW-NORMAL-SELECTION.md)。[输入表](paths.tsv) 采用原稿 57 行中的编号，第二列为降次类型，其后八列为真实乘法次序。`a.b` 表示枢轴为 $a+b$，`a.b:z` 表示消去旧项后得到新枢轴 $z$。

## 检查对象

给定这 32 条历史，分别在原始的整数赋值处求出一个 $57\times57$ 非奇异系数子式，并计算沿三次槽的四次枢轴斜率变化。这里保留普通 0 至 56 次各行，最高系数也可变。脚本是预备 Lean 输入的算术复核。它没有证明历史穷尽、排除其余 25 行或控制实闭包。

1. [check.py](check.py) 按寄存器创建次序分配整数参数，保留重复乘积相减之前的数组长度。每个整数同时携带对全部参数的一阶导数，按乘法法则逐项卷积。直到检验每个新枢轴以上的系数和全部一阶导数在该点精确为零，才对矩阵取余。
2. 23 张图只需通常的首项抵消。另 9 张图为 17、18、22、23、24、36、37、45、46。输入和必须从高到低匹配，其中第 22 和 45 行还要补偿一个二次项。改写后的参数仍保留原来的列号。无效列不会被选入可逆子式。
3. 对每张图按列从左向右选 57 个主元。在模 1009 上同时检查选出方阵与候选逆的两个乘积。全部首项、八个新增枢轴的主系数和所选行列式都非零。非零模余数保证相应的整数子式非零。
4. 固定未选参数，以 $J$ 表示选出的系数矩阵，$\tau$ 为首一四次枢轴的三次系数。解 $Jv=e_3$，在同一张图中计算 $d\tau(v)$。下列 11 项非零，且 $14\tau Y_{56}-Y_{55}$ 在这些点也非零。其他 21 组在所测点上该差值及其全部一阶导数都为零。单点为零不推出多项式恒等式。

|原稿编号|32|45|47|48|49|52|53|54|55|56|57|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|沿 $X^3$ 的 $d\tau$ 模 1009|460|437|111|947|256|883|282|484|177|402|539|
|$14\tau Y_{56}-Y_{55}$ 模 1009|959|426|828|167|688|41|41|707|791|666|318|

## 复现

以 Python 3.10 或更新版本在仓库根目录执行，保留断言。仅需标准库。`--emit` 可省略，使用时指定一个新文件。

```sh
D=Monograph/Audit/EightFlags
work=$(mktemp -d)
python3 -IB "$D/check.py" --emit "$work/flags.json"
```

输出按原稿编号排序，包含原始参数、各枢轴主系数、目标系数、选列、模 1009 子式、行列式、逆矩阵及斜率信息。`columns` 从零编号，`minor` 的行从常数项排到 56 次。生成的 773,353 字节文件 SHA-256 为 `a6be886eef361abf62612442d43c81309c422c21c6bf5d6172beffad887444d0`。

有固定研究提交时，可再运行[交叉核对](compare.py)。沿用上述临时目录，提取四份指定原件。脚本导入前三个 Python 文件之前会再次核对摘要。

```sh
rev=084c682fdabdd61b3dacb44b6bfecb195a22f322
for f in eight_flags.py synthesize.py bellman.py eight-flags-replay.txt
do
  git show "$rev:MultiplicationBudget/general-degree/$f" > "$work/$f"
done
python3 -B "$D/compare.py" "$work"
```

在同一参数点上，把完整系数雅可比左乘 0 至 56 的范德蒙德矩阵，与原研究脚本按赋值点反向求导所得矩阵比较。32 份矩阵的全部 108,870 项相等。原始 `eight_flags.py` 独立运行的输出在统一换行后与 `eight-flags-replay.txt` 对应区段完全相同，SHA-256 为 `0d809358c0487971ef5dee86da972a963bfe0f00efb0b62be574d6b211b1a4ce`。
