# 从实际一次来源到代数对应的费用与取回

这份目录区分三类证据。几何命题是待独立复核的手证，采用的外部结果与预印本在各页列出。整数程序只复算指定数据。Lean 只覆盖下表中的抽象有限结论。一般有理霍奇猜想仍未解决。

## 读法与手证范围

1. [高斯八点构造](./gaussian-cube.md)、[边缘周期](./edge-period.md)、[转移](./edge-transfer.md)、[改变极化](./change-polarization.md)与本册第 1034–1049 份相连。第 1046、1047 份已收录部分几何内容。具体的第三外幂构造依赖八点族、周期移动与所引纤维支撑论证，给出指定 Hermite 型的秩六结果。改变极化需保留已有的一次来源及逆，有奇相对秩等条件。未覆盖任意非范数型。[多周期](./joint-hodge.md)还要验证域的联合次数、实际来源与允许重复份数。
2. [反射域](./reflex.md)、[任意小来源](./source-bounds.md)、[重复次数](./repeated-budget.md)、[酉群读法](./weyl-budget.md)、[最低费用](./weyl-frontier.md)、[联合费用](./joint-front.md)从本册第 1043–1045 份出发。CM 模型用指定的对称 Galois 作用，满酉模型用相应的完整超越自同态及群描述。单个因子的维数上限、全部因子的总维数、上同调次数是三个不同的量。费用下界在手证所列的所有阿贝尔来源中成立，要求实际代数达到时另需相应的外幂和修正行列式几何输入。
3. [一般稀疏读数](./source-sparse.md)、[不限单体的总维数](./source-unbounded.md)、[最小来源刚性](./source-rigidity.md)区分轨道限制与各标号共用一批行的限制。奇数半长的整倍数时有同时取等的有限模型。把模型转成阿贝尔簇仍需各页的 Hodge 结构、极化、同源类和代数对应论证。
4. [六维全部重数](./six-powers.md)、[近顶端系数](./coefficients.md)、[十维的五个点](./fifth-window.md)区分 CM 取向与满酉群最高权的要求。六维模型在 $r=3,7$ 时的费用不同。十维窗口含 $r=36a-b,\ 0\le b\le4$ 的霍奇可行性，未构造一般十维满酉情形所需的第五外幂代数箭头。
5. [混合取向的整生成](./mixed-integers.md)给满酉群的一组充分必要读数，十维的三张曲面尚待构造。[任意一次对象与实际源](./odd-tensor.md)、[奇数检验](./odd-tests.md)、[任意光滑射影源](./source-contraction.md)分别说明可以代数分裂的情况、如何辨别单个奇读数、以及无需源端原始投影时能取回的联合满射与转置单射。成立前提是实际代数张量给出所需读数。已有相同型的抽象霍奇子结构不足以作为这个前提。[椭圆取回](./elliptic-odd.md)只用指定 Cynk–Hulek 三阶模型，目标为同一椭圆的一次，允许各因子所有上同调次数。

6. [奇次重合与取回](./odd-overlap.md)、[接回第 1115 份的指定图](./odd-primitive.md)直接处理一般有理霍奇类。单图允许用高次对应在已有参照上的输出作检验，全部有理方向可逐个取三次输入。[整份代数循环的二倍尺度检验](./odd-dyadic.md)给指定方向去掉逐槽与总本原要求。[支撑上的实际奇偶投影](./odd-sign.md)给单个三次整体本原输入去掉奇偶要求。[三份复制直接取回](./odd-cubic.md)对任意中维三次循环用一张三角收缩图，不要求本原或奇偶；按较低余维归纳，每一步的已知部件可以分别扣除。数值常数只对特定的平方重合与量词成立。这些均为手证，尚未为一般输入构造所需的几何对应。

7. [二倍尺度的有限合成](./odd-powers.md)把谱投影步骤改成有明确误差估计的有限次合成。[正定三张量的等号分类](./odd-triangle.md)证明四分之一以上**同一张三份收缩图**必给非零向量，等号且图消失时只能来自平面三角形。[真实曲面上的输入](./odd-surface.md)给固定有理曲面上经背景扣除的光滑不可约输入。在指定不变背景内，取回一条已知除子方向需要三份，抵达四分之一时任意多份也失效。这是运算次数的严格差别，未排除额外几何背景直接给出该除子。[数组复算](./check_triangle.py)核对 140 组两方向展开和 495 个有理参数取值，不能替代一般不等式的证明。

8. [全偶输入的取回](./odd-minimal.md)、[一维缺口](./odd-one-gap.md)在较低余维有理霍奇类已代数的前提下，逐槽无奇项的中维输入可用任意奇次数 $r$。超过 $(1-2^{1-r})/3$ 就有新方向，若只余一个方向，超过 $8/(r+1)$ 也够。两者都用极小化与不变量论，尚须独立复核。[最优高次重合的极限](./moment-limit.md)区分纯原始张量和上述全偶输入。若高次最优值未按 $O(r^{-1/2})$ 或更快衰减，则目标已在纯霍奇二端代数支撑内，并具有一组有限轨道矩。此时奇偶极限只能为零或正整数的倒数。有限轨道中如何分出单点仍有缺口。

9. [完整光滑族的背景](./relative-surface.md)、[任意向上封闭预算](./relative-universal.md)、[逼近三分之一](./relative-band.md)固定同一张 Fermat 曲面和同一个除子差，允许各幂上对完整光滑族单值群具有有限轨道的全部代数类为背景，给标记输入的每次使用计费。这里沿用第 1120 份前两节的几何构造。运算限在上同调类上，以外积、对应、收缩与线性组合进行。额外给出除子本身或对任意新选子族取背景会改变问题。

10. [三份与五份的严格差异](./odd-three-five.md)在全部正定对称奇张量上给一张三份图的统一保证值 $1/2$，从下方任意逼近仍可须五份。下界随构造扩大曲面次数。三次单独看是 $1/4$，结论为向量非零。[奇偶混合输入](./odd-signed-all.md)在较低余维归纳下给整份一般奇次数循环 $5/8$ 的三份充分值。这一数并未证明最优，且都还缺对任意目标构造通过阈值的几何输入。

11. [有限根与实在的参数盖](./moment-packet.md)把极限为正的单个方向送到最低首一方程，允许全偶混合系数。由该式的真实循环在参数族上作有限 étale 盖并取总空间有理霍奇类，保留余维。二点情形的每份 de Rham 共轭均有理，但尚未把根本身实现为循环。

12. [可动 K3 来源](./moving-k3.md)、[删除一个混合因子](./moving-mixed.md)、[最小超越秩与参数维数](./moving-rank.md)在任意固定光滑射影靶上取出实际类。来源为一张 K3 的任意自幂，若相对于固定靶的模参数超越次数至少为其超越秩 $m$ 的一半向下取整，则所有实际对应的有理霍奇像都代数。即使与任意其它固定来源混合，该 K3 也可删除。更弱的独立参数仍能降低来源的超越秩。局部的全实乘法变式要求指定二次型及周期嵌入。附加小秩表另用八维预印本，主门槛不使用它。

13. [分裂韦伊类的联合参数检验](./moving-weil.md)可用于另一种来源。对每份实嵌入和每组实嵌入分别有门槛，从一张合适的参数片取得固定靶中的实际类。起点来自第 947 份的分裂数据，条件要求实际对应和平坦读数。第 11–13 条均为手证，没有为任意给定目标供应所需来源。

14. [整块精确横截](./moving-linear.md)给分裂情形的单侧酉阵端到端线性证明。[真子方块](./moving-rectangular.md)处理一阶全消失时的二次扰动。[任意变换的精确缺口](./moving-shapes.md)把最优读数写成两边外积上杨图支撑的最大相交格数。沿任意给定递增预算链可选同一列最优图，换成不可比较的预算则可能必须换图。后两项仍为手证。

15. [非分裂酉族的混合幂](./moving-weil-mixed.md)在每个实处签名 $(n,n)$、$n\ge3$ 时处理所有实际混合对应。每组 $J$ 需周期秩至少 $|J|(n^2-n+1)$。允许非分裂型，固定端没有预设标准猜想。单个实处给出少一维即不能保证两端分开的真实混合例。此条为手证。

16. 下面几项接同期 K3 工作稿第 61、62、66–77 份。首篇[奇 Arf 的柄](./odd-handle.md)求出四元数型负号重数的正交单值。[典范跳跃纤维](./odd-cover.md)把实际体积类补齐，所以在极一般的偶数属 $g\ge4$ 底曲线上，这些特定的奇偶精化覆盖及中间曲线、Jacobian、阿贝尔等源因子的任意混合幂都满足普通有理霍奇猜想。底族的拓扑单值须在映射类群中有有限指数，包括平面六次族。[整数加强](./odd-arithmetic.md)另用正型子群及相反幺幂根基给奇型的算术性。均只针对指定满射与交型。

17. [一组横截交点](./marked-cover.md)与[多组交点](./marked-colors.md)沿真实辫子校正标记。[相对边界平凡的局部四角星](./four-star.md)另产生一枚三阶幺幂，能在[预先固定任意辅助曲线](./four-kernel.md)时保留 K3 全部二级作用。结合[十二点射流](./four-jets.md)与[联合参数下限](./four-support.md)，至多十二个分歧值时，若要让对应曲线的张量范畴同极一般双平面的前二十个非平凡原始外幂有非零交叉，分歧值集必须比其基数至少多一个独立超越参数。[任意偶次数](./even-double.md)给 $d\ge6$ 时的连通版和 $r\le d+6$ 的相应下限。预先固定可数代数闭子域，取极一般底；附加动点版本另要求极一般联合参数。没有把幺幂三阶误作体积循环的代数性。

18. [全部偶次数的整核](./even-integral.md)给整个系数空间和预先固定的任意横截标记上的二级像。再看受限系内部。[过 $d+2$ 点](./even-fixtures.md)可用一个最高重点的格直接计算。[任意 $2d$ 个过点的三行检验](./even-jets.md)将第 17 条联合超越参数下限的点数范围提高到 $2d$。[铅笔的整生成](./even-pencil.md)、[两倍次数端点](./even-limit.md)与[可约高重点](./even-monoid.md)共同给出任意 $d\ge6$ 偶数、任意 $r\le2d$ 枚能被一张光滑 $d$ 次曲线同时通过的点，在这个完整受限系统内仍有全部原始整单值，保持标记曲线同位作用平凡时仍有全部二级整单值。前两项使用同期 K3 手稿 75–77 的整格和 Spin 计算，另列出签名改变时的同余输入。几何均为手证，未把任一额外对数截面或原始行列式的代数性作为假设。

19. 接同期 K3 手稿第 81、83、88、90 份。[三次铅笔](./cubic-contact.md)在一般八次曲线上把指定二十一项配对同时为零的铅笔公共基点总长度压至五以下或等于五。[特选曲线](./cubic-basefree.md)给无基点二十二次铅笔。[一般曲线上的四次铅笔](./quartic-basefree.md)既去掉特选曲线条件也保留全部四十六个互异读数，给光滑四维参数族。在固定底六次式上，最后这批解的二十一个点忘掉铅笔后却只形成至多十九维的像，因此直接取二十一次积推前必为零。无基点性、截面不跳跃、像维足够与最终代数循环非零彼此有别。精确算术见[三次式脚本](./cubic-pfaffian.py)与[四次式脚本](./quartic-pfaffian.py)。

20. [一枚切点](./quartic-lift.md)把这一批四次铅笔的无序点像维数补到二十一，还可从这批点唯一恢复原八次曲线与两个辅助曲线。这里 $h^0(\nu)=5$，$h^0(\Gamma)=1$，无基点、四十六个读数互异。附[有限域核算](./quartic-lift.py)。[逐点反号](./quartic-sign.md)证明这一批候选仍然直接失效，二十一个点在固定一般双平面上各自可单独反号。核算使用 Python 与 NumPy 的整数运算，需开启断言。与第 19 条不同，此处的三项交替网尚为手证与计算。

21. [平方方向平移](./square-shift.md)将反号检验与同组 K3 第 95 份的截断方法联用。[固定有序像](./finite-branch.md)进一步不要求任何平移，在极一般双平面 K3 上证明唯一一份平面像若能承载非零原始行列式，则使全部标号的分歧值乘积为平方的光滑六次式只剩有限多张。[逐坐标赋值](./finite-coordinate.md)和[两槽切向](./finite-web.md)去掉了共同次数要求。八次以上的偶数分歧双平面上，所有次数可同时只除外有限多条曲线。六次时无条件保证至多二十二次。还可参看[同一解消的所有外幂](./joint-exterior.md)，连接第 83 份的奇数中心与逐点开根。这里均假定有非零候选后再给出约束。

22. [双平面角环面及分组对称幂](./double-powers.md)接同组高次超曲面自乘 I–III，在几何亏格个对称组以内不限制各组重复次数。[Hilbert 概形长度](./hilbert-length.md)区分普通有理猜想中首次需要行列式的精确阈值与广义猜想目前可覆盖的范围。对相对固定 $X$ 极一般的双平面 K3，前者为 $231$，后者覆盖 $1,2$。这并未取回 K3 的未知行列式。

23. [最后一枚逆像](./ks-last-fiber.md)由典范二形式的留数控制，在两槽同属一参数曲线支撑且原始交替非零时，给极一般二次极化 K3 上两侧系数各至少 $1122$。[有限覆盖的特征](./ks-abelian-base.md)和 [Clifford 指数](./ks-clifford-index.md)适用于任意属的底曲线，极一般情形下一维特征若有旋量贡献，底属减去通常 Clifford 指数至少 $255$。也约束指定 Kuga–Satake 阿贝尔簇的任意有限阿贝尔商里的曲线。

24. [非交换覆盖上的竖向部分](./ks-nonabelian-base.md)直接限制底属和群表示大小。[射影直线上的一次式移位](./ks-spin-shift.md)及其[九维方体加强](./ks-spin-cube.md)再给出极一般二次极化 K3 的 Kuga–Satake 同原因子上的曲线 gonality 至少 $127$。利用[任意底曲线的推前](./ks-push-cycle.md)，有限阿贝尔群商内曲线的正规化属至少为 $378$。附[整数复算](./ks_fock.py)，核对九维方体邻域与两列边界模型的秩。以上都是实际曲线来源的限制。

25. [任意关联的曲线、阿贝尔簇与 K3 点概形](./ks-mixed-products.md)给普通有理霍奇类的三种情形，含有两份旋量一次位置时准确需要指定 KS 对应；至多一份时仅在 K3 侧达到 $21$ 个不同对称组后才另需行列式。[整混合结果](./ks-mixed-integral.md)得到极一般二次极化 K3 至多二十次幂与三条曲线之积在所有余维的整霍奇猜想，其中两条 gonality 至多 $126$，第三条任意。[紧边](./ks-ring.md)给出所有 $|a h|,\ a\le64$ 的整曲线正规化均可直接使用，并将环形行列式见证的中心次数下界提高到 $2\cdot130^{19}$。

## Lean 审计

| 包 | 本批模块 | 引用已核验文件 | 显式 theorem | 逐项公理审计 | 证明依赖路径 | 主要入口 |
|---|---:|---:|---:|---:|---:|---|
| [SymCost](./SymCost/AUDIT.txt) | 26 | 含 RectCap 原有两份 | 173 | 229 | 77 | [精确容量](./SymCost/SymCostWeylExact.lean)、[联合界](./SymCost/SymCostResults.lean) |
| [SymRange](./SymRange/AUDIT.txt) | 17 | 15 | 83 | 105 | 68 | [稀疏行](./SymRange/SymCostSparse.lean)、[容量取等](./SymRange/SymCostOptimal.lean) |
| [SymSix](./SymSix/AUDIT.txt) | 26 | 24 | 166 | 233 | 93 | [系数测试](./SymSix/SymSixRestriction.lean)、[全部费用](./SymSix/SymSixFinal.lean) |
| [OddSource](./OddSource/AUDIT.txt) | 20 | 0 | 60 | 78 | 67 | [标量检出](./OddSource/OddDetect.lean)、[整表](./OddSource/OddIntegral.lean)、[同时最坏费用](./OddSource/OddFinal.lean) |
| [CubicReturn](./CubicReturn/AUDIT.txt) | 18 | 0 | 59 | 90 | 55 | [带号三份图](./CubicReturn/CubicGraph.lean)、[明确数值](./CubicReturn/CubicFinal.lean)、[尺度选择](./CubicReturn/CubicSample.lean) |
| [TriangleReturn](./TriangleReturn/AUDIT.txt) | 24 | 5 | 106 | 147 | 85 | [四分之一与等号](./TriangleReturn/TriangleSharp.lean)、[达到](./TriangleReturn/TriangleEquality.lean)、[样例](./TriangleReturn/TriangleSurface.lean) |
| [MovingSource](./MovingSource/AUDIT.txt) | 16 | 0 | 58 | 81 | 56 | [同时横截](./MovingSource/MovingMeet.lean)、[单块](./MovingSource/MovingOne.lean)、[少一维反例](./MovingSource/MovingCounter.lean) |
| [QuaternionReturn](./QuaternionReturn/AUDIT.txt) | 5 | 0 | 19 | 31 | 15 | [交叉取回](./QuaternionReturn/QuaternionCross.lean)、[离散群乘积](./QuaternionReturn/QuaternionGroup.lean) |
| [StarKernel](./StarKernel/AUDIT.txt) | 6 | 0 | 22 | 36 | 17 | [三叶词](./StarKernel/StarTriple.lean)、[交换子](./StarKernel/StarWord.lean)、[整系数取回](./StarKernel/StarNormal.lean) |
| [LocalFifth](./LocalFifth/AUDIT.txt) | 4 | 0 | 11 | 20 | 6 | [十六维格与六维表](./LocalFifth/FiveLocal.lean)、[取整配对](./LocalFifth/FiveSlot.lean)、[三行次数](./LocalFifth/FiveJet.lean) |
| [QuarticContact](./QuarticContact/AUDIT.txt) | 5 | 0 | 27 | 47 | 23 | [二十五点有理配对](./QuarticContact/PolarRational.lean)、[整表](./QuarticContact/PolarGrid.lean)、[根基](./QuarticContact/PolarRadical.lean) |
| [SpinSource](./SpinSource/AUDIT.txt) | 5 | 0 | 12 | 17 | 10 | [权轨道](./SpinSource/SpinOrbit.lean)、[两个大因子](./SpinSource/SpinCount.lean)、[禁用两极值轴](./SpinSource/SpinBlock.lean) |
| [IsotropicSpin](./IsotropicSpin/AUDIT.txt) | 4 | 0 | 14 | 21 | 13 | [反交换子](./IsotropicSpin/IsoPair.lean)、[固定分块](./IsotropicSpin/IsoSplit.lean)、[属界](./IsotropicSpin/IsoGenus.lean) |
| [SpinCube](./SpinCube/AUDIT.txt) | 6 | 0 | 25 | 43 | 24 | [闭邻域](./SpinCube/CubeTree.lean)、[分组](./SpinCube/CubePair.lean)、[应用条件](./SpinCube/CubeFull.lean) |
| [VerticalSpin](./VerticalSpin/AUDIT.txt) | 4 | 3 | 12 | 20 | 15 | [旋量旗](./VerticalSpin/VerticalNull.lean)、[联合读数](./VerticalSpin/VerticalBudget.lean)、[指数](./VerticalSpin/VerticalIndex.lean) |

数字按本次审计记录计。模块包含各包的公理入口。首包的 RectCapBound、RectCapExact 与本册第 1045 份 RectCap 中同名源文件逐字节一致，作为复用项计入首包原始记录，不能重复计作新增结果。后两份费用包依赖的原文件按 SHA-256 固定。公理项除了定理也检查选定的定义、结构与归纳类型。路径数来自编译后逐项读取的实际证明依赖。

- SymCost 在有界轨道、整数行、容量表和净占用模型中证明下界、达到与条件下的联合费用。入口包括 exact_weyl、joint_minimum、pair_period、sharp_ten。
- SymRange 在允许各坐标为有理数且同一批行面向全部平衡标号的模型中证明峰值容量。peak_exact 的取等输入为奇半长，倍数由 midPower 指定。未证明一般实域下降、表示论和几何来源的对应。
- SymSix 的 initial_prices 和 all_prices 检验表格的初始项和全部后续同余类。Restricted.spectrum 是明列的系数测试假设。近顶端的有限公式已核验，从真实外幂表示到该公式仍有手证步骤。Sharp 和 RestrictedSharp 是不同模型。
- OddSource 在具有 $\{0,1\}$ 权、迹零块与读数恒等式的谱表上，证明整生成、互素及传递的二幂标号奇数读数推出迹零块消失。另核验三、五位置矩阵、循环例的模七缺口，以及带号和表的整除判据和两个费用的共同极值。未把张量对偶、代数群、曲面构造或任意光滑射影源的几何结论纳入此包。

- CubicReturn 的 explicitSuccess 从已归一化的实数组、各面范数、单变量极值检验及边上的带号配对表推出三份收缩非零，核实 $0.435516853$ 这个充分值。powers 在双范数及分块估计的假设下确认尺度和合成次数。smallCov 与 signBound 确认两种有限加权分布的奇次矩界。signed_isolation 确认给定奇偶号和坐标下的正负谱。未把这些数组识别为真实几何操作。其充分值针对混合号读数。

- TriangleReturn 在任意有限维实内积空间、任意正交单位基上从头证明对称三线性型的结论。quarter 和 nonzero 核验三份图消失时全部单位纯幂读数平方至多总平方范数的 $1/4$。classify 给非零读数取等且图消失的双向分类，归一化换基后恰是平面多项式 $X^3-3XY^2$。sharpTwo 核验二维达到，binaryJump 和 binaryEdge 核验样例的退化。证明包括换基、单位球极值、驻点、切片本征基和等号，无需另给这些条件。此包只覆盖正定三张量与图的数值，不含几何实现、任意奇次数和不定号推广。

- MovingSource 的 transverse 从所有联合坐标投影的秩条件，取同一组有双向酉逆的左矩阵，实现全部输入同原切面及各块对称阵之和的分解。single_transverse 给单块 $(n-1)^2$ 的充分值，sharp 给少一维时不能覆盖的具体空间，反面允许两边任意可逆矩阵。已核验实际酉扰动、最大秩、逐块线性下界和对偶恢复，未涉及几何周期与非分裂的真子方块推广。

- QuaternionReturn 的 obtain_all 由两组相反投影的交叉表、可逆标记和平方权 $0,1,4$ 的线性条件，证明四元数柄的全部矩阵系数可取回，允许各自改变取向。extract 和 bracket 另验正型手稿两条离散幺幂乘法。几何上的扭转存在、完整李群和算术性为手证。另有[四元数局部独立复算](./check_quaternion.py)调用 [review_handle.py](./review_handle.py)。

- StarKernel 的 actual 对任意有理双线性空间中已给的五根交阵，逐次计算三叶星反射乘积、逆和两词交换子在全空间的作用；在轴非零条件下得到轨道单射。square、nil3、not_nil2 核验平方公式、立方零及给定非零配对时的严格性。normal 核验二次差与本原整数取回。未将曲线的星关系、Milnor 纤维的整嵌入、Spin 同余定理、过点射流或 Hodge 群识别写成 Lean。

- LocalFifth 从给定的 Seifert 张量整交阵，以内核归约核实六份指定向量的完整交阵、嵌入单射以及每个平方 $-2$ 的根在这块中有配对一的整伙伴。另从三行次数与各处求值条件核验多项式 $UW=V^2$、双点导数消去及 Bézout 数值反差。未形式化 Seifert 识别、消失球群定理和射流几何。另有[有理消元脚本](./check_five.py)核对十六阶行列式和六份向量。

- QuarticContact 的 matrix 对特征零域中两枚任意不同时为零的参数，核验五维交替型的根基可由其中一枚坐标单射读出。从给定的四次式值和两项导数、二十五个格点上的有理留数求和，经过整分母核对、三枚 Pfaffian 及其联合检测，直至核空间单射。四次式脚本中第五个基向量乘二，圆锥二次式和原函数分别放大二倍和十二倍后再除回，所有有理型作用在同一基上。未在 Lean 中形式化符号求偏导、几何留数识别、一般性传递、Grassmannian 交和避让或推前。

- SpinSource 在共同的半整数余根条件、任意反号和霍奇圆的两种读数假设下，核验十个坐标至少产生 1024 枚权。任一份二倍根读数要求至少两个属不低于 512 的因子。若另给属与曲线次数界，则两侧次数各不低于 23。两轴同时极值时任何一次表均无非零权。sharp 只在有限权表上取等。李群输入、几何曲线、截断和实际非零配对不在此 Lean 包中。

- IsotropicSpin 从反交换子关系核验单核、正交双核和非正交双核的 $256,128,0$，在固定补核交维数单调时核验跳跃。forced_genus 还使用明列的截面界、两条线丛的度数和条件或同次数核交模型，导出属至少 $255$。未形式化旋量变分、覆盖几何、线丛定理本身或 Clifford 指数增量。

- SpinCube 对任意九方体子集，以逐位切片归纳核验闭邻域上下两段的界，再核验单色分组取出与混合情况的数值结论。budget 从所列分组或混合投影、秩和维数条件导出 $d\ge126$。尚未形式化移位、方体退化、混合权产生纯项、边界刚性或几何应用。

- VerticalSpin 复用 IsotropicSpin 三份源码。series 从反交换子旗及给定的联合单射，逐步核验核维数减半和 $512\le2^d d(d+1)g$。cliff 以两份线丛的 Riemann–Roch 与 Clifford 数值条件和完整子系余维条件核验 $255+c\le g$。没有将单射的几何来源、直和分解或曲线定理本身形式化。

各包用 Lean 4.37.1，mathlib 提交 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf。进入相应包运行下列命令，路径换为已构建的固定版本 Lake 依赖目录，保持各包相邻。SymRange 和 SymSix 可用 --base 指定 SymCost 位置，SymSix 另可用 --range-base 指定 SymRange 位置。TriangleReturn 可用 --base 指定 CubicReturn 位置。VerticalSpin 可用 --base 指定 IsotropicSpin 位置。

~~~text
python -B verify.py --packages PATH
~~~

脚本核对依赖提交，在新目录从源码重编本包与所需的本地依赖，编译标志为 --trust=0 -j1 -DwarningAsError=true。检查公理只来自 propext、Classical.choice、Quot.sound，另查指定证明路径，运行本包模块重放与对应审计入口的 leanchecker --fresh。各包 AUDIT.txt 保存实际核验记录。未声称形式化几何背景，也不把多个包中复用文件的重编次数当成新增数学量。

## 独立复算

[高斯代入](./verify_gaussian.py)、[反射域样例](./verify_reflex.py)、[六维字符](./rank3_check.py)、[近顶端](./rank3_near.py)、[十维窗口](./fifth_boundary.py)分别按各页说明复算。计算检查与 Lean 的可证范围独立。其它交叉审阅脚本只供对应的支线查错，未作为本组几何结论的公理。
