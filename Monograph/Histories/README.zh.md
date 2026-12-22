# 第一章　按实际乘法历史排除低维分支

研究原件为 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [classification.md](../../MultiplicationBudget/degree32/classification.md)。沿用 `a5a198e1b220c489102b2731ae0338fdfc3c084d` 的 [Legacy4371](../Legacy4371/README.zh.md) 核心，新增包的命名空间为 `MultiplicationBudget.Histories`。入口为 [Main.lean](Main.lean) 的 `classification`。本包不修改核心，不决定三族并的全局稠密性。

## 正式结论

从 $1,X$ 出发，以实线性组合作为免费操作。程序允许冗余、常数乘法、零因子、高次中间结果、同次相消和自由读出。输出要求**恰好 32 次**。在 $\mathbb R^{33}$ 中保留从常数到最高项的全部实系数。

1. [程序列表](Programs.lean) 中 `Program` 保留每步的两个实际多项式和先后顺序。`Legal` 检查两个因子都已可用，`finalState` 每步用旧空间加该乘积的线性跨度更新。`history` 只把每步左右因子的自然次数从小到大排列，零多项式自然次数按 0 记。`program_iff` 对任意门数、任意输出与旧 `Computes` 双向等价。`programImage_eq` 将列表直接接到逐步带标签的 `Walk`。
2. 对每个长度至多六的标签序列 $h$，[program_classification](Programs.lean) 证明该历史输出含非空欧氏开集，或其欧氏闭包含非空开集，两个判据各自都等价于 $h$ 属于 A、B、C 三条历史。[image_eq_wire](Match.lean) 和 `programImage_eq` 对每条保留历史给出与对应原始 35 权重图在非零首项域上的集合相等。无固定权重的额外限制。
3. [excluded_cover](Exclusion.lean) 给出**所有其他历史的整个输出并**被有限多个至多 32 参数的多项式像覆盖。`labelled_obstruction` 给一份统一非零的 33 元实多项式，在每条被排除历史的输出闭包上为零。`excluded_no_interior` 对整个并集的闭包给出空内点。即使一个点也属于 A、B 或 C，这些结论仍然成立。
4. [labelled_output_decomposition](Match.lean) 证明原实恰 32 次输出是 `dominantOutputs` 与 `outputs Excluded` 的并，允许交叠。历史版 [cover_with_hypersurface](../Legacy4371/MatrixCertificates/MultiplicationClassifyResult.lean) 只要求每个输出落在三图中或落在一个零集里。这里从实际因子标签重新构造各分支参数覆盖，未用旧输出析取推断新的排除结论。

### 维数上界的含义

[Covered](Cover.lean) 的定义为一族输出可由有限多个 $k$ 参数的多项式像覆盖，较小的参数空间可补无效参数。`Covered.dependence` 对任意 $r>k$ 和任意 $r$ 个输出多项式函数给出一个统一非零代数关系。证明在每个参数片用代数相关性，再将有限个非零关系相乘。`Covered.obstruction` 取 33 个原坐标，利用连续性把关系推到闭包。零集若含开集，关系多项式就恒为零。文中数值均为这一意义下的上界，除三条有开像的历史由 `exact_main_bound` 证明不能小于 33 外，未声称其余上界都是最小参数数或实际维数。

## 严格增长的二十条历史

[Schedule.lean](Schedule.lean) 对每个枢轴表从实际可用次数中取有序对，要求新次数严格增长，排除已经超过 32 或剩余各步全翻倍也达不到 32 的分支。`schedules_iff` 证明递归枚举的充要性。对 $D=[0,1]$，`catalogue_iff` 取六步且末次等于 32。[Catalogue.lean](Catalogue.lean) 中 `table_computed` 用内核检查完整有序对表及全部上界，`table_size` 检查条数和无重复，`table_filter` 只留下三条上界为 33 的历史。`strict_parameters` 对任意表项给出多项式覆盖。`catalogue_witness` 证明表中每一条都能读出 $X^{32}$。

下表第一个乘法均为 $1+1$，单元格中的加号表示两个因子次数之和。完整的标签是各列的**因子对**。

|序号|第二门|第三门|第四门|第五门|第六门|上界|
|---:|---|---|---|---|---|---:|
|1|1+2|1+3|4+4|8+8|16+16|28|
|2|1+2|2+2|4+4|8+8|16+16|28|
|3|1+2|2+3|3+5|8+8|16+16|30|
|4|1+2|3+3|2+6|8+8|16+16|31|
|5|2+2|1+4|4+4|8+8|16+16|30|
|6|2+2|2+4|2+6|8+8|16+16|32|
|7|2+2|2+4|4+4|8+8|16+16|31|
|8|2+2|2+4|4+6|6+10|16+16|32|
|9|2+2|2+4|6+6|4+12|16+16|32|
|10|2+2|4+4|1+8|8+8|16+16|30|
|11|2+2|4+4|2+8|8+8|16+16|32|
|12 A|2+2|4+4|4+8|4+12|16+16|33|
|13|2+2|4+4|4+8|8+8|16+16|32|
|14 B|2+2|4+4|4+8|8+12|12+20|33|
|15 C|2+2|4+4|4+8|12+12|8+24|33|
|16|2+2|4+4|8+8|1+16|16+16|30|
|17|2+2|4+4|8+8|2+16|16+16|31|
|18|2+2|4+4|8+8|4+16|16+16|32|
|19|2+2|4+4|8+8|8+16|8+24|32|
|20|2+2|4+4|8+8|8+16|16+16|32|

第 12、13 行的枢轴序列均为 $2,4,8,12,16,32$，第五门因子不同。[alternate_example](Witness.lean) 证明两条历史都输出 $X^{32}$，第 13 行的闭包仍无内点。这个例子同时排除了“仅记录每步乘积次数已经足够”和“按输出归属即可恢复历史”的读法。

[Degrees.lean](Degrees.lean) 从首一枢轴表和实际正次数恢复两个因子的索引。抽出常数和非零领项标量后，被丢弃的交叉项都是已可用的线性组合。[Updates.lean](Updates.lean) 和 [Strict.lean](Strict.lean) 在每一步取原始因子参数数与消去旧枢轴后空缺行数的较小值。若第一因子次数为 1，其归一化后无可变低项，第 10 行只能按真正变化的最高次数 5 收费。$0,1,2,4,6$ 后的 $6+6$ 步只需一项高系数和四个空缺行。最后读出加 8 个权重。

[Prefix.lean](Prefix.lean) 把三次翻倍后的空间置于 $1,X,X^2,G,H$ 的跨度内，$G=X^4+cX^3$，$H=G^2+uX^6+vX^5+wX^3$。[Depth.lean](Depth.lean) 沿指定标签传播这五个符号的形式次数。若输出形式次数不超过四，则第 23 至 32 项仅需 9 个参数，另给低 23 项各一个参数。[Wires.lean](Wires.lean) 对完整权重证明实际次数，借用核心 `exact_degree_open_image` 给出带标签的开像。[Normalize.lean](Normalize.lean) 和 [Match.lean](Match.lean) 又把每个对应标签程序改写成同形状的 35 权重电路。后者保留多项式输出，不要求变换前后每个中间寄存器完全相同。

## 重复、抵消与末门越界

[Cut.lean](Cut.lean) 与 [Delay.lean](Delay.lean) 从真实运行找第一次未严格增长的乘法，记录此前空间的最大次数见证。若末门越过 32，旧空间至多 32 次，读出只有完全忽略末门才能恰为 32 次。冗余乘积则可删掉，其他门的标签顺序保持。五门能达到 32 次时，每步都只能翻倍。其余非增长程序也被迫在额外一步之前和之后全部翻倍，否则剩余最大次数不足。

[Swap.lean](Swap.lean) 在实际运行上交换相邻两门。较低乘积的两个正次数因子均严格低于前一门生成元，不能含该生成元的非零分量。交换后两个产品的上确界空间相同，后续依然可用。[Reorder.lean](Reorder.lean) 证明额外因子次数只能是前面已有的二次幂。若不同，把额外乘法移到较大因子的生成之后，得到表中被排除的严格历史。若相同，移到相应的原翻倍门旁边。`exhaustion` 给出完整析取。额外步骤若只使用常数或零因子，乘积可在旧空间读出。

令 $1\le i\le j\le5$。`duplicate i j` 表示第 $j$ 次翻倍后，额外使用两个次数均为 $2^{i-1}$ 的因子。`duplicate_bound` 与 `duplicate_table` 给所有允许的实际位置相同的上界。`duplicate_witness` 逐位置证明可以读出 $X^{32}$。

|重复高度|原稿上界|本包上界|依据|
|---:|---:|---:|---|
|2|25|25|回到二次以下的整个空间，余下四次翻倍|
|4|29|28|四次以下的整个空间，后续参数数为 $3+7+10+8$|
|8|31|31|双八次平面的三个主元片共用五参数上界，再加 $8+10+8$|
|16|32|32|两门使用八次前缀，最后再相乘，形式次数至多四|
|32|32|32|两门使用十六次前缀，读出仍满足形式次数至多四|

**重复 4 的一点改进。** 放宽到全部四次以下空间 $\Pi_4$。首一 $F_8$ 消去 $\Pi_4$ 后只留下第 5、6、7 行的三个参数。下一个首一积写成
$$
 (F_8+f)(F_8+g)=F_8^2+F_8(f+g)+fg,\qquad f,g\in\Pi_4.
$$
$f+g$ 的常数倍 $F_8$ 已在旧空间，另余四槽。$fg$ 消掉 $\Pi_4$ 与首一 $F_8$ 后至多有第 5、6、7 行三槽，合计七槽。等价地，[costs_four](Witness.lean) 使用变化次数至多 12，低于等于 12 的旧枢轴为 $0,1,2,3,4,8$，所以空缺数为 $13-6=7$。原稿使用这步的原始因子数 8。末次乘法仍可用 10 槽，最终读出 8 槽。$28$ 是更紧的覆盖参数上界，没有证明实际维数等于 $28$。

对重复 8，[Repeated.lean](Repeated.lean) 只用旧四次空间里的两个因子，调用核心 `DualEight.cover`。同次差的三个候选方向均可消元，差为零也包括在内。重复 16、32 的证明通过形式次数而非相消后的实际次数进行。因此不需要差多项式首项非零的额外假设。

## 复现

采用 Ubuntu、Python 3.10 或更高版本、Lean 4.37.1 与核心锁定的 Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。以下命令从仓库根执行。`CORE_BUILD` 应指向使用 [核心脚本](../Legacy4371/verify.py) 的 `--build-dir` 保留的已验证目录，内含锁定依赖、核心源码及其编译对象。如尚未准备该目录，先按核心说明单独构建。

~~~sh
export LEAN_NUM_THREADS=1
python3 -B Monograph/Histories/check.py --core-build "$CORE_BUILD"
~~~

要保留新增模块的编译对象以及包括私有声明的逐项输出，可用下列命令。

~~~sh
work=$(mktemp -d)
python3 -B Monograph/Histories/check.py --core-build "$CORE_BUILD" \
  --build-dir "$work/proofs" --report "$work/history-declarations.json" \
  --replay-lock "$HOME/mf25-4371/heavy-replay.lock"
~~~

共享主机复跑时使用的 `--replay-lock` 路径如上。脚本逐个模块调用 `flock`，核验一个模块后即释放锁。单独运行可省略该参数，或指定所有核验任务共用的另一处锁文件，其父目录应已存在。编译与重放均设 `LEAN_NUM_THREADS=1`。

[检查脚本](check.py) 比较核心源码指纹，从已验证核心的 `lake env printenv LEAN_PATH` 取得依赖路径，在空目录按有向依赖次序单进程编译本包。每份源码使用 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`。再由 [Audit.lean](Audit.lean) 导入全部本地证明模块，检查每个常量的 `collectAxioms` 和 `#print axioms` 输出一致，仅允许 `propext`、`Classical.choice`、`Quot.sound` 的子集。用 `LEAN_NUM_THREADS=1 leanchecker -v Histories.<模块名>` 逐模块重放并核对集合。默认比较 [AUDIT.json](AUDIT.json) 与 [DECLARATIONS.tsv](DECLARATIONS.tsv)，`--record` 用于维护者重写这两份记录。

本包的重放范围限于新增模块及其导入环境。核心对象和 Mathlib 的独立重建不在上述命令内。独立数学复审与盲审分别记录。
