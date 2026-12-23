# 研究线增量

以 [固定四树](SOURCE_INDEX.md) 的 R 为基线。本次新增研究提交 dc3d2c31e60dd7632b8da1705f81d90909f7c215，共 7 个文件有变化。以下文件位于 MultiplicationBudget/general-degree。两项均为待审稿件，无 Lean 声明，未做公理检查或独立复现。

## 06-JP56 · JOINT-PLANE-56.md 第 9–32、135–242 行

中心化首一 56 次目标，固定高块 h=(N₅,…,N₅₄)，低读出 A=N₄、B=N₃。稿件主张 49 参数映出 50 维高块空间中的不可约超曲面。一般实参数且间距正时，中心高块有邻域使 48、54、56 的同次实闭包之并覆盖整个低平面。每个预定紧集可缩小邻域后仅用 48 和 54。另在非空开参数部分，二者可在共同邻域覆盖全平面。局部族单独不足不推出完整历史不足。

先核验 §1 映射的秩和不可约性、§2 横截性及单侧可达，分开处理紧集与全平面上的量词。§6 两个计算与脚本还需形成可重放证书。

## 06-PS56 · PLANE-SWITCH-56.md 第 12–54、118–195 行

在前项 (4)–(9)、商平面基底和方向同构条件、K 非零、各 kᵢ 非零、二次式 k(r)=Kr²+(p−a)r+d 无重根等条件下，三局部族在充分小的局部选择下能于某高块邻域联合闭包覆盖整个低平面，当且仅当三个 kᵢ 有两种符号，或全同 K 号且 k 有两个不同实根严格介于 r₅₄ 与 r₄₈ 之间。遗漏的开集沿 A 的逃逸尺度依赖 1/|δ|。这不排除完整历史另有程序填补遗漏。

依赖 06-JP56。先形式化导数商矩阵给出 k 的恒等式及特征线分类，另需局部逆映射和非紧读出的一致估计。

## 第二次增量 · f8df25d8feaee03040f7218827c325611d164443

两项待核源命题，均未形式化、未重放数值脚本、未独立审查。

- 06-HS，HORIZONTAL-SWITCHES.md 第 8–30 行。一般实高块 h 上，历史 54、48 的有限参数零斜率线分别通过 48、47 联合实现 |B−B₀|<ε(1+|A|) 的带状区域。不能排除仅极限达到的线。先验证高块固定条件和换支一阶导数差。
- 06-PF，POLE-FOLD-54.md 第 19 行起。一般实前 48 参数且 t≠0、间距正，行列式 b₅₄ 关于最后读出为有实单根的三次式。在每个实根附近，54 和 48 联合覆盖低平面的闭包，一整侧由 54 的连通曲线精确实现全平面。先核验判别式、根的单性和切点横截条件。

## 第三次增量 · 72e349106622b2c4d8e384cdbf3050d48a56ec59

以下高块为 N₆ 至 N₅₄ 共 49 项，低读出 D、A、B 为 N₅、N₄、N₃。与 06-JP56 的 50 项高块不同。以下均为候选，尚无 Lean 声明、公理检查或独立验收。

- 06-TW，TILT-WINDING-56.md 导言及 §1。56 和 57 实有序参数曲线的端符号与覆盖充分条件。须在真实程序参数上核对端点和延拓，不能从复单值群直接推出。
- 06-V56，VERTICAL-56.md 第 3–18 行。有限目标、|t| 趋无穷、u/t 趋有限实数下，若前缀极限空间包含 Π₅，则固定该高块的全部低三元组在闭像中。须形式化 Grassmann 极限中的向量逼近。
- 06-V57，VERTICAL-57.md 导言及 §1。两个特定坐标图分别给出固定高块下穿过无穷斜率的实读出平面族及条带。需证明八门实现和稠密条件，只在相应开集主张。
- 06-VF，VERTICAL-FIRST.md 第 13–31 行。一般实图 8 下联合 57 和 54 的两个通道；同一高邻域及常数 c>0 对全部实 D,B 覆盖 |A−A_*|<c(1+|D|+|B|/(1+|D|)) 的闭包，非中心点有解析局部右逆。先核对无共同一阶退化。
- 06-V48，VERTICAL-48.md 第 3–30 行。图 8 每个指定空间至少四条双侧实解析延拓，四对一阶变化不落在两条平行线之并。一般实提升下非中心带有不同历史的正则实现，未覆盖无实提升的高块。先重建四组基和参数替换。

## 第四次增量 · 347d2f08754e40cf52929d306837d76e145d945b

- **06-OJ** · OBLIQUE-JOIN.md 式 (1) 及主定理。中心化首一 56 次，固定 N₅,…,N₅₄。第三空间满足 C₅=−2t，取给定正间距和一般性条件。历史 47、48、54 的真实极限共用一条斜线。斜线位于联合闭包内点，附近离开该线的带内至少两类有精确实现。未推出每个一般高块都存在这种中心。需将三类参数退化与七个自由行从门输出验证。
- **06-PP** · PROJECTIVE-POLE-54.md 导言。第三寄存器全射影族上的条件绕数判据。固定 K=(N₇,…,N₅₄) 正则值，在保护条件内的紧圆分量上计算 (fₐ,f_b) 对 (a,b) 的绕数。仍需其余参数方向的隔离边界条件。
- **06-HA** · HORIZONTAL-AUDIT.md §1。原研究分支的独立复核补充了有限初始程序的例外集维数论证，与 06-HS 和 06-PF 挂接。原稿复核不能替代形式化审计。

## 第五次增量 · 13eca4e588cd3954533418cfe376f1700dca5924

- **06-ML32** · MOVING-LABEL-32.md §1。一般中心化首一 32 次普通切片，以 ABC 全部有真实有序提升的标量谱为准。探针曲线的响应和匹配标签允许变化。须构造真实图、紧化图和弱第五乘积相容性连接，保留最坏误差比较中的剩余项。
- **06-ML44** · MOVING-LABEL-44.md 导言。每个中心化首一实 32 次目标的弱 C 表示要求 h≠0。任意弱第五乘积的真实可实现性通过 44 次真实标量谱并中的孤立点检验，探针多项式曲线次数至多 88。反向误差比较保留 Γ′，未证 Γ′ 一般消失。
- **06-FH** · FINITE-HEIGHT-TEST.md 表与式 (1)。在指定通常中心和试验保护量界 R≥2 下，两条曲线分别取 7 和 22 个正样本。中心不采样，响应相互独立，测试对象是同一个试验 V 上到真乘积加旧移位的截断距离。需证明共同高度比较和关于 R 的多项式损失，不能只证每次有标量响应。

此两次增量未纳入 Lean 机验、独立审计和证书重放。

## 第六次增量 · 截至 deff24de60016c89b35b4e5c54b258a4f5243f87

仍是原始实数同次模型下的待审命题，无对应 Lean 端到端结果。下列脚本输出和审稿记录是后续复验输入，尚未作为证明采纳。

- **06-SP6** · e601a21a7b20aecebfa0a98d73d9fdf73e574232 的 SIXTH-PATHS.md 式 (1)、SIXTH-AUDIT.md。首一中心化 56 次，c₆≠0，所有 7≤j≤54 的 |hⱼ|≤2⁻⁹⁰|c₆|^((56−j)/50)，则对三至五次及更低坐标的任意取值有第 56 号八门精确程序。X⁵⁶+Π₆ 的 c₆=0 特例另接旧构造。须按修正后的 14 段区间上界复验，并把路径、接缝和配平连到实际电路。高块未任意化，未推出 d(8)=56。
- **06-OR55** · a1740c4abc0aaced30a3cacdc4ee097a15b8e3da 的 OBLIQUE-RIGIDITY.md、ROOT-SLOPE-55.md 和 OBLIQUE-AUDIT.md。55 号放松前缀，非零斜率，保留整个末乘前空间时，接入其他主导历史当且仅当 a=−2t。须穷尽 47、48、54 的可达构造及无界参数的极限，并区分空间、整线和逐点覆盖。
- **06-QC56** · deff24de60016c89b35b4e5c54b258a4f5243f87 的 QUADRATIC-COVER-56.md、VERTICAL-CUT-56.md。固定高块及容差，保留两个方向，扣除无穷分量对后若有 n 对且无自反分量，则至多 1+n(n+1)/2 个符号选择。每个选择可用至多四条倾斜数据排除，或夹住三次投影后与水平区间拼合。逐图核对闭包、跳跃、误差传递和 21 弦方向。尚无覆盖所有高块的接触证书。

## 第七次增量 · 92fede652f219ce24f3b58c832a6d7c1c1db0851

**06-FS56** · FREE-SEVEN-56.md。固定带活动三次项的四次式、五次式和七次式前缀，居中十四次式可分别作为 49、48、56 的第五门极限新增方向。七次式的六次项非零时，55 的五门空间无法逼近。再接两组乘法和末乘，在一般高位实中心的低平面上至多两个点未由内部性判据覆盖。尚无 Lean 声明。需核对共同前缀的逐项极限、49 高位映射的满秩证书、实中心是否存在的前提及两个例外点的逻辑范围，不能由一阶证书失效推出实际遗漏。

## 第八次增量 · 9d657e1cc5227f0efd739648dab704d2649bc628

**06-RS56** · ROOT-SHIFT-56.md 引言、式 (1) 及其局部覆盖定理。沿 06-FS56 的共同七次空间加入 47 号路径。47、48 的一阶速度相同，二阶项随四次根方向平移的斜率不同。一般中心下，把两处一阶例外仍未补齐的参数约束在三个半直线的有界交中。一处开集上给出全部平移和任意低读出的覆盖带，另一处开集的四个局部族可共同遗漏。待核原始四组程序、统一邻域、半直线方向与根区间。局部族遗漏不能替代全部历史的共同缺口，未断言每个高块都存在实中心。

## 第九次增量 · 截至 9ea7dc7de137b6e6733250df74551554fd62fbdf

两项为研究候选。原件脚本和复核记录仍须重建为精确证明，尚无端到端声明。

- **06-FI56** · bbb69f662844ed0907781afa59f9a3cb9bb31ad3 的 FREE-SEVEN-INVERSE.md 与 FIXED-LOW-FLAG.md 式 (1)。给定中心化首一 56 次的 54 至 21 次 34 个自由高位，预定四、五次方向的三次系数。在例外超曲面外，56 号同一连通族提供连续截面。例外集上 49 号保持高位精确，并按指定极限处理第三方向。需要真实逆、例外判据及下方七项配准，不外推到余下 14 行。
- **06-TX56** · 9ea7dc7de137b6e6733250df74551554fd62fbdf 的 TWIN-X.md 式 (1)–(2)。给定首一七次 M、首一居中十四次 R，在同一 48 号七门空间逼近 1 至四次、M、R 及两个 (R+aᵢM)²−μᵢ，μᵢ 各自任取于 Π₁₁。通过末乘接回八门实同次闭包。该量词不提供整个 Π₁₁ 的共同读出，也不把闭包视为每点精确。需核对两个极限的同一前缀和实分支证书。

## 第十次增量 · 截至 4a388239b340fae0a4715a08c4b71aff4461a71d

相对 9ea7dc7d 有 34 个文件变化。下列为待形式化的研究记录。原稿脚本运行和秩表都不计作 Lean 核验。当前第一、八章的固定稿未改变，StructureCompetition/README.md 增加了受限前缀的入口。

- **10-PC** · f95f651f72420fcf3b4b547c007e2f2892591bb4 的 PREFIX-CONTACT.md §1。四次乘法得到枢轴为 0、1、2、4、5、6 的六维空间。允许的三参数集为非空有限仿射子空间之并，最大维数为 0、1、至少 2 时，续接两次普通乘法的开像与实同次稠密边界分别为 (22,20)、(24,22)、(24,24)。只对指定前缀模型成立。待核实全体续接、统一开缺口和各维数的双向界。
- **05-PF** · 5c206f472c8dcf813027676dda14a40e5230b0ab 的 PREFIX-FREEDOM.md §1。在预算 6 至 11 的代数最大次数处，达到开像所需的前四步可实现空间族的最小半代数维数依次为 9、9、5、6、6、6。需给出全历史下界与各阶构造，不能把开像和稠密性相混。
- **05-AR** · d1f5a4241a05155094b3b768beff3a67fd9d036f 的 AFFINE-RUNS.md §§1–3。对两种边界分别控制二阶差分亏量、连续非正二阶差分区段的长度，并排除最终周期。平坦点的频率下界有额外的离散凸性和奇偶条件，需保留。先从统一二阶渐近式建立求和估计。
- **05-MB** · 4a388239b340fae0a4715a08c4b71aff4461a71d 的 MOVING-BLOCKS.md 首表。16 至 22 次乘法给出 D 的下界 228、256、288、320、354、390、432。要核对真实程序与模素数满秩证书。原拟在 16 至 20 维持斜率 32 的两端被更高见证排除，未确定这些预算的最大值。
- **06-待排** · 49a83363、32fe6a71、86afaf24、7b07d948、ba1e5f94、d7b0e1d9 的 TWO-MINORS-56、ONE-MINOR-56、ONE-ANGULAR-56、H7-TWIN-56、DETERMINANT-CONTACT-56 及配套审计。按当前优先级只登记来源，不据此判定精确边界。

## 第十一次增量 · 截至 bfe7be2166e30c48d77a2bcfe1cf2b30564ff84a

相对 4a388239 共 61 份文件有变化，集中在 G 和 J 的检查点。以下编号仅跟踪新增稿件。除 01-RD、01-SPEC 已有机验外，其余指向数学手稿，不计作 Lean 结论。

- **05-OR**　afc6b96a21001cd3bc6da882f69b0de5d685c017 的 OPEN-RUNS.md 将开像证据补至 32 门。20 门的下界由 354 提至 355。只给 D 的下界。
- **05-F15**　ea4678901b6b079b38112127662c976daa0c54a8 的 FIFTEEN.md 给出 D(15)=200，实同次 160≤d(15)≤200。需要无中间次数限制的终端历史排除与满秩构造。
- **06-AF**　ed51ebb7d351a327743404efc55f7700d727f322 的 AFFINE-PREFIX、AFFINE-COUNTEREXAMPLES 及关联页。前缀空间含整个仿射轨道，仍限于指定族。未给无约束反例。
- **01-RD、01-SPEC**　53f90cfff7cc298c0101556d4853dc8b110cabbc 的 REAL-SPECTRA-67.md。五门 15–17 和六门 21–28 的 [11 个真实程序](RealDegrees/README.zh.md) 已经机验。[逐次数总表](Spectra/README.zh.md) 已完成 0 至 6 门可能次数和六门实系数判别。七门 33–40、42 次精确、41 与 44 次开像和 43 次无内点暂只登记。
- **03-W6、06-W7**　a576a0e10b61ce49e6af7d71ad3e4bd03a6c5583 的 WEAK-SIX、SCALAR-67、TWO-WEAK-7、ONE-ORDER-7。有限放宽候选须经过真实乘法检验。不同实分支上出现相反符号不足以判定某条分支过零。
- **03-C6、06-C7**　bfe7be2166e30c48d77a2bcfe1cf2b30564ff84a 的 SIX-CIRCLE、SIX-ENDS、SEVEN-CIRCLE、SEVEN-ENDS、SEVEN-SPACING 与 STATUS-67.zh。六门两条已知实圈的外向有向贡献相反。其余端尚未排除，绕数与原有序图的复度需分别计数。六、七门最大值问题仍未由此解决。

## 第十二次增量 · 截至 3a7c90a6b44c8d29c2166a5e65f51f15816b5f83

相对 bfe7be21 共有 65 份文件变动。下列七门结果仅登记，不改已定的章节顺序。六门区间证书和脚本为定点复现，尚未给出相应的 Lean 端到端证明。

- **03-BR**　30ecc07f467464e00f2db01c043dc1e6e1a5c58f 的 BOUNDED-READOUT.md 处理两条轴曲线的八种有界读出边界。有界对象是多项式 W 的系数向量，原有参数和操作数仍可逃逸。不能由此排除无界读出。
- **06-44**　5a9b395edbc1c67b4f3b1cea6938fda8bb778499 的 ONE-SPECTRUM、POSITION-COUNTS、RAY-ESCAPE-7 和 WEAK-WALL 区分有限实位置、可校正位置与真实乘积。f638aebd9fbb05fc4c49516814a6b1e55ffff91f 的 NODE-JET-7、MARKED-CONORMAL-7 给结点处的标记检验。3a7c90a6 的 SEVEN-CONE-44、SEVEN-VOLUME 另给 44 次系数盒的局部构造和体积估计。
- **03-B32**　212fb40e0bfa812fdffb38ebab54fd2b037855f9 的 B-CONE-32 和 B-CUBE-32 给首一中心化 32 次的真实六门充分条件。后续 [B-THREE-32](https://github.com/nuodeng33/open-math-lean-studies/blob/3a7c90a6b44c8d29c2166a5e65f51f15816b5f83/MultiplicationBudget/general-degree/B-THREE-32.md) 同时使用第 29、27、25 三行。第 29 行为零时给闭包结论。其他情形的候选缺口必须满足三个严格不等式，不能据此断言候选点均为漏点。
- **03-V32**　同版 [SIX-VOLUME](https://github.com/nuodeng33/open-math-lean-studies/blob/3a7c90a6b44c8d29c2166a5e65f51f15816b5f83/MultiplicationBudget/general-degree/SIX-VOLUME.md) 的单位系数盒中，未覆盖体积占比上界为 $170783434253371/6578477405660160000$，精确覆盖占比超过 99.997403%。逐行权重和有理积分计算已复跑。此结果未排除同时缺口，亦未给复泛型次数的奇偶性。

从 3a7c90a6 的 G 目录单独归档，在 Python 3、python-flint 0.9.0、SymPy 1.14.0 下启用断言运行 `bounded_readout`、`bounded_readout_check`、`b_cone`、`b_cone_check`、`b_cube`、`b_three`、`b_three_check.py caps-50.json`、`six_volume`。八份标准输出和四份随稿 replay 记录的对应区段逐字核对相同。两套三行检验均通过 16 个盒，复验的是指定程序和有理数值，尚需形式化误差包含、几何恢复及积分论证。

## 第十三次增量 · 截至 3722ed15319dce4853d8fc3fde9189a10450f299

相对 3a7c90a6b44c8d29c2166a5e65f51f15816b5f83 共 8 个提交、115 份文件，新增 20,656 行、删除 17 行。G 目录对象为 `311310cc7bd4c862dcdcdac826b9efc7cfee41fa`。下列条目记录研究稿范围及定点算术复算，未并入 Lean 定理计数。

- **03-B32**　40fea82b 的 [B-FOUR-32](https://github.com/nuodeng33/open-math-lean-studies/blob/3722ed15319dce4853d8fc3fde9189a10450f299/MultiplicationBudget/general-degree/B-FOUR-32.md) 加入第 23 行，给出非零第 29 行时的四个必要缺口条件。四个面分别检查了 24、8、406、320 个盒。同期 [SURFACE-32](https://github.com/nuodeng33/open-math-lean-studies/blob/3722ed15319dce4853d8fc3fde9189a10450f299/MultiplicationBudget/general-degree/SURFACE-32.md) 考察假定存在缺口时的路径与可能的边界。
- **02-A32**　d46d4891 的 [NEGATIVE-A-32](https://github.com/nuodeng33/open-math-lean-studies/blob/3722ed15319dce4853d8fc3fde9189a10450f299/MultiplicationBudget/general-degree/NEGATIVE-A-32.md) 给出任何实四次式八次幂处的局部密度一。完整的 27 行系统在指定样本处有至少八个互不相交的正则实解，简化图的无解不能直接用于完整图。c3b20795 的 [QUARTIC-CONIC-32](https://github.com/nuodeng33/open-math-lean-studies/blob/3722ed15319dce4853d8fc3fde9189a10450f299/MultiplicationBudget/general-degree/QUARTIC-CONIC-32.md) 和 [接触分析](https://github.com/nuodeng33/open-math-lean-studies/blob/3722ed15319dce4853d8fc3fde9189a10450f299/MultiplicationBudget/general-degree/QUARTIC-CONTACT-32.md) 进一步比较两个缩放区域内的程序。
- **03-Q32**　fb8cf2bf 的 [四次余式判据](https://github.com/nuodeng33/open-math-lean-studies/blob/3722ed15319dce4853d8fc3fde9189a10450f299/MultiplicationBudget/general-degree/QUARTIC-POWERS-67.md) 以模四次式的余式三次系数非零给出横截方向。32 次的 1,746 个格子通过整数检验。该结果保留局部半径与方向条件，不排除收窄的开缺口。
- **06-44**　66663863、880395f5、e3baf1d5 和 3722ed15 分别涉及七门三行与体积、四行条件、[四次超曲面的同次闭包](https://github.com/nuodeng33/open-math-lean-studies/blob/3722ed15319dce4853d8fc3fde9189a10450f299/MultiplicationBudget/general-degree/QUARTIC-WALL-44.md)和边界切向场。七门条目仅登记，未从 32 次的复算推得 44 次结论。

在上述 G 目录的独立归档中，用 Python 3.14.4、python-flint 0.9.0、SymPy 1.14.0 启用断言运行。十六次标准输出与九份随稿 replay 对应段逐字相符。依次为 `b_four`、`b_four_physical`、`b_four_check`、`negative_a32`、`negative_a32_check`、`negative_a32_physical`、`negative_a32_point`、`a_pressure6`、`bc_affine6`、`a_pair6`、`quartic_conic32`、`quartic_lines32`、`quartic_raw32`、`quartic_contact32`、`quartic_power_physical`、`quartic_power_check`。两个 B 校核脚本使用 `b-four-seeds.json`。末项使用 `32 --jobs 2 --progress`，工作进程从 5 改为 2。实程序抽样脚本在两个次数各核对 160 组。这里的抽样和精确盒验证须与原稿中的邻域论证区分。

## 第十四次增量 · 截至 b3cd8abe8abf60191859a75731dcb3b824cbc70e

相对 3722ed15319dce4853d8fc3fde9189a10450f299 共 12 个提交、148 份文件，新增 28,462 行、删除 17 行，G 目录对象 `9bc4f7018a26de60f5554199a9241fd030c1496d`。以下为分批原稿索引，七门结果只登记。每项仍需单独的端到端证明。

- **02-PL32**　26b8bdc1 至 fc5c7f1e 的 [PLANE-FIBERS-32](https://github.com/nuodeng33/open-math-lean-studies/blob/b3cd8abe8abf60191859a75731dcb3b824cbc70e/MultiplicationBudget/general-degree/PLANE-FIBERS-32.md)、[EVERY-LINE-32](https://github.com/nuodeng33/open-math-lean-studies/blob/b3cd8abe8abf60191859a75731dcb3b824cbc70e/MultiplicationBudget/general-degree/EVERY-LINE-32.md) 及四阶、七阶损失复核处理高部选择。给第 30 至 19 行施加十个独立实线性条件，解平面中有无界实解析曲线。曲线上每个高部允许任取十九个低系数，所得目标在 A 类同次闭包内。逼近过程中允许高部改变。
- **02-SQ32**　843c53ca、df625695、c70c18b1、a7219f75 的平方中心族参见 [SQUARE-ZERO-32](https://github.com/nuodeng33/open-math-lean-studies/blob/b3cd8abe8abf60191859a75731dcb3b824cbc70e/MultiplicationBudget/general-degree/SQUARE-ZERO-32.md) 与 [SQUARE-POSITIVE-32](https://github.com/nuodeng33/open-math-lean-studies/blob/b3cd8abe8abf60191859a75731dcb3b824cbc70e/MultiplicationBudget/general-degree/SQUARE-POSITIVE-32.md)。十三次测试的适用范围是指定的退化首层。正二次系数的分支给局部体积密度一，未给全邻域覆盖。因 `negative_a32.py` 新增了可选的三个平方参数，原默认选项及配套复算也重跑了。
- **06-Q67**　607ad6a2、f8807022 的 [QUARTIC-DENSITY-67](https://github.com/nuodeng33/open-math-lean-studies/blob/b3cd8abe8abf60191859a75731dcb3b824cbc70e/MultiplicationBudget/general-degree/QUARTIC-DENSITY-67.md) 和 [ODD-BALL](https://github.com/nuodeng33/open-math-lean-studies/blob/b3cd8abe8abf60191859a75731dcb3b824cbc70e/MultiplicationBudget/general-degree/ODD-BALL.md) 细分四次超曲面上的横截弧、复合式中心及切平面。一般复合式中心的切平面结论和周围全空间的密度结论分开使用。
- **06-N44**　37a08d30、ad1646e4、b3cd8abe 新增 [EIGHTH-ESCAPE-44](https://github.com/nuodeng33/open-math-lean-studies/blob/b3cd8abe8abf60191859a75731dcb3b824cbc70e/MultiplicationBudget/general-degree/EIGHTH-ESCAPE-44.md)、[TEN-ORBIT-44](https://github.com/nuodeng33/open-math-lean-studies/blob/b3cd8abe8abf60191859a75731dcb3b824cbc70e/MultiplicationBudget/general-degree/TEN-ORBIT-44.md) 及带固定九次幂修正的 [NINTH-44](https://github.com/nuodeng33/open-math-lean-studies/blob/b3cd8abe8abf60191859a75731dcb3b824cbc70e/MultiplicationBudget/general-degree/NINTH-44.md)。这些材料不影响本轮独立核验的第 5、9、10 章定理范围。

### 32 次算术复跑

归档到独立目录后，以本地只读 Git 对象供固定的历史图输入。Python 3.14.4、python-flint 0.9.0、SymPy 1.14.0，启用断言。下表 23 项均退出零且标准输出与原稿对应 replay 区段逐字一致。仅核对列出的程序。

|组|脚本及参数|
|---|---|
|A 类旧接口|negative_a32、negative_a32_check、negative_a32_physical|
|交线|vertical_lines32、every_line32、vparallel32、high_losses32、plane_curve32、`audit_vertical32.py .`|
|横截| `odd_ball.py 32`、`odd_even32.py --jobs 2` |
|平方|square_center32、square_constant32、square_special32、square_zero32、square_zero32_audit、square_positive32、square_positive32_check|
|消元|loss_seven32、audit_loss_seven32、`plane_losses32_audit.py --repo .`、loss_four_audit32、`loss_four_critical32.py --full --line loss-four-conjugate32.json`|

复现的是各指定算术子结论，未把脚本一致性计作一般目标可解、全局稠密或原 B 图泛型度的证据。

## 第十五次增量 · 截至 794df6c36377b2ffa3ee7b30b281c63ad5ced897

相对 b3cd8abe 共 6 个提交，G 目录对象为 `7cd4fa486c8144617c4b306b4d39a0868bb3c6a5`，本次归档 SHA-256 为 `2d2a524c996820d70d350b8ddc4225b5551add852f81f56ffb8dc8ffc3123f62`。各原稿所属章和版本对象见[逐稿表](RESEARCH_ROUTES.tsv)。

- [CUBIC-PAIRS-67](https://github.com/nuodeng33/open-math-lean-studies/blob/794df6c36377b2ffa3ee7b30b281c63ad5ced897/MultiplicationBudget/general-degree/CUBIC-PAIRS-67.md) 允许选取任意两处低三次层坐标，普通整条直线的方向和中心参数按原文给定。不可直接推广到所有三次层。
- [ORDINARY-356](https://github.com/nuodeng33/open-math-lean-studies/blob/794df6c36377b2ffa3ee7b30b281c63ad5ced897/MultiplicationBudget/general-degree/ORDINARY-356.md) 在 32 和 44 次分别给出非零三元组在普通 3、5、6 槽的正则实现，允许另加任意 $e\in\langle1,X,X^2,X^4\rangle$。零三元组另论。
- [BOUNDED-INTERPOLANTS-44](https://github.com/nuodeng33/open-math-lean-studies/blob/794df6c36377b2ffa3ee7b30b281c63ad5ced897/MultiplicationBudget/general-degree/BOUNDED-INTERPOLANTS-44.md) 在文中列出的极限情形控制还原前两份插值二次式。位置可以合并或逃逸，不能预设两判别式都有统一正下界。

在隔离归档中开启 Python 断言，使用 Python 3.14.4、python-flint 0.9.0、SymPy 1.14.0。需要本地编译的步骤调用 WSL 中 Lean 4.37.1 所附 clang。本次 30 条命令均退出零且与各自的记录一致。按命令作键的结果文件 SHA-256 为 `bf55f9339f4efc8e07dc30083306319aa8251590db12091fba79804f0b29dfeb`。

|原稿分组|运行项，文件名省略 .py|
|---|---|
|插值、接触及分裂|bounded_interpolants44、double_four44、even_blocks44、even_double44、seven_double_review44、split_contact44、split_label44、split_rows44|
|普通坐标|ordinary35、ordinary356_native、ordinary356 各取 32 和 44，另跑 ordinary356_physical|
|两项三次层|cubic_pairs 各取 32 和 44，均加 `--trap --jobs 3`|
|32 次相关计算|finite_escape32、quartic_windows32、quartic_windows32_audit、square_apex_witness32、square_apex32、square_region32_check、square_turns32、square_windows32、tilt_axis32、tilt_negative_b32、tilt_positive_axis32、tilt_rank32、tilted_square32|

## 第十六次增量 · 截至 b5d3e5857e08b9d1cd624e0e67c8308badcb98fa

相对 794df6c3 共 10 个提交，G 目录对象为 `3994831fe0256124778a5897e0df7ac10bed41ce`，本次归档 SHA-256 为 `7ffed92546aa4c9a668ce5fe39997079e9492fd133606fc9636d96157ae0d9da`。范围覆盖纯幂中心、平移、低位自由系数、七个位置及幂零计数。

[普通 45 维主稿](https://github.com/nuodeng33/open-math-lean-studies/blob/3ffef6aeef231580e742e9387df715ab2098bb6a/MultiplicationBudget/general-degree/NIL-PHYSICAL-44.md) 对应 3ffef6ae。四个局部转变同时出现和两个共同紧盒中的计数分开验证。计数对象是指定区域中的四维形状，允许交换两个位置。此处的 45 是普通目标系数个数。

在 3ffef6ae 与 b5d3e585 内容相同的七份脚本上，逐一核对 `nil_pairs44_direct`、`nil_compensation44`、`nil_five44`、`nil_secant44_direct`、`nil_secant44`、`nil_secant44_signs`、`nil_secant44_symbols` 的原始输出，全部一致。七项结果 SHA-256 为 `65d9538d4fbd4e7028cae9c49da4d00733eec79706d2831b35a0f411a7727f31`。

另以[幂零商环复算](Audit/PairCharts45/README.zh.md) 核对五标记例和补偿例。使用给定的 17 个点和三个核方向，直接读取一、二阶系数，与原插值脚本比对。28,509 个一阶项及 129 个二次项均相符。此证据限于模 1583 和模 101 的指定图，不能单独保证实分支存在、实分裂或盒内穷尽。

### 44 次纯幂的五个面

在 b5d3e585 的 [SOLID-44](https://github.com/nuodeng33/open-math-lean-studies/blob/b5d3e5857e08b9d1cd624e0e67c8308badcb98fa/MultiplicationBudget/general-degree/SOLID-44.md) 上从第一行重新运行完整整数复核。使用原脚本、原 C++、原始 `pure-center44.txt`，运行 `python -B solid44.py pure-center44.txt --all-faces --jobs 2 --trap --progress 1000 --log all.jsonl`。原生 Windows，Python 3.12.14、python-flint 0.9.0、clang 23.1.3。未使用续跑日志。输入标识 `3984b14e6c0376d42fd77ee6f8ae6d5c55e6cfbf933fa90fdb485d2427deca84`。

五个面分别有 161、1,034、6,499、3,149、4,196 行。全部 15,039 个编号恰好各一次，全部成功，三项守卫余量均严格为正，最大收缩比向上取整到十亿分之一后为 0.999945007。统一换行、去除耗时后与原稿输出逐字节一致。将每行前四项按编号排序，以无空格 JSON 取 SHA-256 得 `4a4d2c95a8a7a93d81acb87298ec9d7737482d0cb7dfdfcdf9bd89887cc29a32`。本项复现的是原稿指定五面分割及计算证书，实目标的覆盖定理仍需完整 Lean 连接。

## 第十七次增量 · 截至 9cb4492429ef0e7cd4545874d4c7b2ac36c991f2

G 目录对象为 `827aae7b9b8445ffbc006270d209a5c9602ee68e`。本次直接归档该目录，SHA-256 为 `a7cf7acacdb168fbf80a7fdf972dc3f5af7271c05995fc109c2b7ed54ff09a9a`。相对 b5d3e585 新增四篇原稿、三个脚本和三份输出，另有入口更新。

[NIL-MARKED-44](https://github.com/nuodeng33/open-math-lean-studies/blob/9cb4492429ef0e7cd4545874d4c7b2ac36c991f2/MultiplicationBudget/general-degree/NIL-MARKED-44.md) 用单标记曲线上的横截零点检验正则配对，保留倒数位置与全部守卫。[NIL-POTENTIAL-44](https://github.com/nuodeng33/open-math-lean-studies/blob/9cb4492429ef0e7cd4545874d4c7b2ac36c991f2/MultiplicationBudget/general-degree/NIL-POTENTIAL-44.md) 在两个线性枢轴可逆的开图上将弱条件降为两个方程。[NIL-AVOID-44](https://github.com/nuodeng33/open-math-lean-studies/blob/9cb4492429ef0e7cd4545874d4c7b2ac36c991f2/MultiplicationBudget/general-degree/NIL-AVOID-44.md) §6 对一般三次层 $W$ 的判据要求同一条正则曲线的**同一连通分量**上取到乘积 $B_+$ 的正负两种符号。两点分属不同分量时没有这个推论。

三个原始脚本均以断言开启的 Python 3.14.4 和 python-flint 0.9.0 重跑，退出码均为零，标准错误为空。对照逐字节标准输出得到下表。

|脚本|核对对象|标准输出 SHA-256|
|---|---|---|
|nil_potential44.py|两个形状各十个目标上的有理恒等式比较|`6ab8e76b2ba8e612dee4c8e59e0163ff0caa7020f7cf960dce5fe709f7b5d5ad`|
|nil_avoid44.py|模 65521，三个齐次系统列秩 674、419、419，另验公因式与例外高行|`ffc1105053ecc9f8efd6d08605ee6a9050970468bda97d22ae71637834557320`|
|nil_rank44_direct.py|模 65537，改用另一截面和方向导数行，列秩仍为 674、419、419|`e9be462eb334cfc96211ffc4c32cc7ba22b2ce87fc174b3c30c6cc06b70559e7`|

秩与代数式复算不提供同分量的异号点。尚不能由此判定一般实目标可解或七门精确值。
