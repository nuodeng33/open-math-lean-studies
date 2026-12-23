# 第十章铅笔选择补篇十二　唯一原标记和整片空间的共同代价

接[同一弱解覆盖每个实方向](PENCIL_TARGET.zh.md)。研究基线 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `PENCIL-SELECTION.md`、`ONE-DIRECTION-SHARED.md` 及 `PAIR-OBSTRUCTION.md`。入口 `SelectionTheorem`，命名空间 `StructureCompetition.PencilSelection`。

## 一、量词与边界

`pencil_selection` 对每个中心首一 44 次实目标 \(Y\)，先给出同一四门前缀 \(P\)、同一首一弱因子 \(F,G\) 及旧读出 \(w\)，满足 \(Y=FG+w\)。写 \(V=P.V\)，\(W=V+\langle F,G\rangle\)。在同一份 `SelectedPlane` 上得出以下结论。

* `SelectedPlane.direction` 对每个 \((a,b)\ne(0,0)\) 和任意分离下界 \(R\)，给出 \(E_1,E_2\in\langle LX^2,LX,X^3\rangle\)，\(aE_1+bE_2=0\)。两个修正读出同时可由同一前缀后的两门给出，原组合整个保留，两个因子第七行及以上各自保留。
* 原平面中的有限位置恰有一个真实乘积标记，无穷位置没有。`TailData.only_mark` 给位置 \(-b_0\)，其中 \(F=A+b_0G+F_0\)。任意要求的间距都有两条有界解析规则和有限弧覆盖。即使只要求给出两个满足乘积关联的有限位置并允许输入无界，也不存在一条覆盖实射影圆的全局连续规则。
* 每一项都可以精确用六门算出。整体同时精确和闭包代价均恰为七。`SelectedPlane.uniform` 对 \(d\ge64\)、任意实系数范数 \(N\)、任意正整数 \(j\) 给一个 \(\varepsilon>0\)。无论预先给哪 \(j\) 个六门程序，都有 \(W\) 内一个 \(N\) 单位向量与这 \(j\) 个空间中每个读出的距离大于 \(\varepsilon\)。中间和最终读出保留六门自然上界内的全部行。`penalty` 与 `all_norms` 在 65 行窗口给正弦夹界和任意范数下的 \(1/j\) 阶。
* `SelectedPlane.pairs` 对 \(W\) 内任意一对 \(f,g\)，当两个近似输出各自要求次数至多 24 时，\(\rho_{24}(f,g)>0\) 当且仅当两者模 \(V\) 独立。零误差当且仅当能够联合精确读出。特别地 \(\rho_{24}(F,G)>0\)。此处的 24 次输出限制与上述整体空间的无额外次数限制分别处理。
* `selected_tail` 对任意有界目标族给统一的充分负四次参数尾段，每个目标、每个尾段参数都具有上述性质。

本批没有推断原目标 \(Y\) 的七门误差正负。改变弱解有可能改变联合可达性。方向选取也允许 \((F+E_1)(G+E_2)\) 变化。一般目标出现同次五门闭包外的 24 次成员是另一个问题。本批处理实数域，未用复输入推广作前提。

## 二、用两个恒等式同时排除所有非零参数

原研究稿先考察可能逃向无穷的操作数。本证明使用含三次坐标的三个齐次方程，直接对每一对真实操作数成立。故不必对操作数提取收敛子列。

变动四门空间记为 \(V_i\)。记 \(Q_i=X^4+\tau_i X^3\)，\(S_i=X^2+(\tau_i/2)X\)，\(L_i=Q_i+dX^2+eX\)，从而 \(S_i^2\) 是旧读出。`AlongPrefix.square` 及 `AlongPrefix.observers` 给出变动的十一项坐标
\[
 T_i^2,\ T_iH_i,\ T_iL_i,\ T_iS_i,\ T_iX,\ H_i^2,\ H_iS_i,\ H_iX,\ L_iS_i,\ L_iX,\ X^3
\]
模 \(V_i\) 的连续读数。极限处 \(T L\) 与 \(H^2\) 同为十六次，消去旧列后的新枢轴等价于 \(-h H X^3\)，次数为 11。\(h\ne0\) 保证独立。前三个平方表终究具有 8、12、17 维。`Scans.cross` 记录 \(H_iL_i\) 的六个低位读数，`Scans.fourth_square` 记录 \(L_i^2\) 的后三个读数。这里 \(T_i\) 在逼近程序中仍可达 16 次。

忽略自由常项，把两输入写为 \(rT_i+aH_i+bL_i+cS_i+d'X\) 和 \(sT_i+e'H_i+fL_i+gS_i+kX\)。共同的未知交项为 \(Z=af+e'b\)，首项 \(m=rs\)。`side_zero`、`lastSide_zero` 对三个行向量 \(u,v,w\) 分别给
\[
    m u_1 Z^2 + u_2 Z + u_3 = 0.
\]
首两行消去 \(Z\) 得到 `obstruction`，记作 \(\Phi\)。另取三行行列式 `cubicTest`，记作 \(\Psi\)。`Scans.pass` 给任意模旧空间的乘积同时满足两式，含 \(m=0\)。在任意观察向量直线 \(p+tq\) 上，两式的次数上界分别为 7 和 5。

当 \(p\) 已同时满足两式时，取十个多项式
\[
   t^a\Phi(p+tq)\ (0\le a\le3),\qquad
   t^b\Psi(p+tq)\ (0\le b\le5).
\]
在 \(\pm1/4,\pm2/4,\ldots,\pm5/4\) 求值得十阶矩阵 \(M\)。若矩阵可逆，解出一个组合在十点取值等于 \(t\)。在零点也相等，差的次数至多十，故这个组合恒等于 \(t\)。`sample_identity`、`DistinctReadings.finite` 因此一次排除每个非零有限位置。另用 \(\Phi(q)\ne0\) 排除无穷位置。

`TenWeights` 存十阶二进有理预条件矩阵 \(B\)，单位 \(2^{-120}\)。`rank_checked` 及 `free_end_checked` 由 `decide +kernel` 验证整数包络。对整个规范化闭盒，\(BM-I\) 的每一项绝对值小于 \(1/20\)。逐行非对角和至多 \(9/20\)，对角绝对值大于 \(19/20\)，故可逆。权重仅用作候选，证明无须假定它是准确的逆。`AlongScans.persist` 将两项非零条件传给任意趋近于规范化 \(A,G\) 的变动读出。`AlongScans.pass` 将实际乘积的两条等式传到极限。

## 三、从变化的六门程序到矛盾

1. `PlaneStages`、`PlaneNormal` 对任意首一 24、20 次对恢复第二、三、四层极限。每层极限维数至少等于对应门数加二。按次数剥掉顶列即确定整层。四次生成元按第四行归一，八次和十二次极限生成元用实际趋近读出选取。
2. `IsolatedPair.fifth_subset` 对第五层的任意极限 \(v+aA+bG\) 使用齐次检验。若 \(a\ne0\)，将整个逼近序列乘 \(1/a\)，由十点恒等式知 \(b=0\)。若 \(a=0\) 而 \(b\ne0\)，乘 \(1/b\) 后与无穷位置检验矛盾。由维数第五层极限恰为 \(V+\langle A\rangle\)。
3. 选第五层 \(p_i\to A\) 和第六层 \(q_i\to G\)。新增六列 \(p_iX,p_iX^2,p_iQ_i,p_iH_i,p_iT_i,p_i^2\) 的极限枢轴是 \(25,26,28,32,36,48\)。`IsolatedPair.delete` 构造线性映射 \(\pi_i\) 固定 \(V_i^2\) 并删去这六列，且 \(\pi_iq_i\to G\)。从允许两因子任意利用第五门的真实第六门，`Removes.project_product` 给 \(\pi_iq_i-c_ip_i\) 是模 \(V_i\) 的乘积。`IsolatedPair.no_second` 对所有实 \(c_i\) 同时排除这种情形。没有给 \(c_i\) 加界。
4. `Program.dilated` 在同一个变换后的程序内给出所有权重的读出。`flag_after_dilation` 取投影算子的一个公共收敛子列，用维数恢复整个规范化平面，从而把原尺度的假设逼近化为 `normalized_no_grass` 的矛盾。`TailData.no_flag` 接回任意窗口和任意范数。`TailData.no_grass` 接回两输出比较。

## 四、作者复验

基线 298 源，按 9、11、9、5 项分四个新目录逐次复验，复用前先逐源核对已通过的旧制品。Lean 4.37.1 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 单线程编译，新增 34 项各一次加锁 `leanchecker -v`。公共导入具名证明 1,901 条，新增 163 条。全导入 5,191 个互异常量，含 3,367 个定理常量。`collectAxioms` 与 `#print axioms` 逐条核对。493 项无公理，260 项仅 `propext`，24 项仅 `propext` 与 `Quot.sound`，16 项仅 `propext` 与 `Classical.choice`，4,398 项依赖三项标准公理。

按 `StructureCompetition/PencilSelection/` 起算的相对完整路径排序，新增 34 源清单 SHA-256 为 `f8c9ca3f5588e37bba144bb641ef560bbf58a670a58619f80e1c383427de9f24`，全部 332 源为 `43918414436b37c66f6bb00ba0d7228e9c74301565dbae011f65edba13d6045e`。

```text
CheckedReadings DistinctReadings ElevenRows FifthLimit GaugeRows IsolatedPair MovingCollision
MovingColumns MovingFifth MovingInputs MovingOrigin MovingRank MovingSixth OnlyMark
PlaneClosure PlaneNormal PlaneStages ProductReadings ProgramScale ReadingLimits ReadingState
ReferenceReadings SampleAccuracy SampleEnclosure SampleFormulas SampleInverse ScaledFlag
SelectedPlane SelectionTheorem TailExclusion TenSamples TenWeights ThirdRelation UniqueRules
```
