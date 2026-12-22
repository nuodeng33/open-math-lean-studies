# 第十章 · 共享读出与逐目标选程序的第三关审查

审查对象为研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 中的 `MultiplicationBudget/general-degree/THREE-SHARED.md` 第 1、3、5 节以及第 2 节用于排除六门的论证。该文件在 `53f90cfff7cc298c0101556d4853dc8b110cabbc` 中字节相同，SHA-256 为 `13dbe431870e402e9d7a862385ab6772b56134b70d13ba5e28aaa0e258b074e3`。

**结论。** [Nested](../StructureCompetition/ThreeShared/Nested.lean) 中的 `nested` 和 `strict_error` 覆盖第 5 节的指定嵌套族、两个共享最小成本、每个目标的实际程序及每个固定正长度菜单的统一正误差。`finite_flag` 给出第 1、3 节中 \(W,K,J\) 的两个共享成本和有限菜单间隙。未发现把一般第六门限制成平行乘积、把极限中的乘积空间直接当作乘积极限、或把先选目标与先选程序互换的问题。以下列明范围及复算细节。本项是源码和数学语义审查，未在本项中另作第四关清洁编译。

## 一、程序模型与非对称量词

[PencilSelection.Program](../StructureCompetition/PencilSelection/Program.lean#L24-L73) 从 \(\langle1,X\rangle\) 出发，每门的两个因子都可从整个旧空间独立选取。原始乘积作为新列加入，旧列全部保留。补零门保持读出空间。因此“有 \(m\) 门程序”也能表达“至多 \(m\) 门”。[维数和次数界](../StructureCompetition/PencilSelection/Program.lean#L95-L138) 来自每次至多新增一列、最大次数至多翻倍。

[Window](../StructureCompetition/ThreeShared/Window.lean) 保留第 0 至第 \(d\) 行。`strict_error` 要求 \(d\ge 2^m\)，同时由逐目标程序推出 \(\deg p\le d\)。在这个范围内系数映射单射且保维，中间次数可超过目标次数。[SharedCost](../StructureCompetition/ThreeShared/SharedCost.lean#L13-L38) 的 `Vanishing` 先选同一列程序空间 \(S_n\)，再要求任意正误差阈值下，所有充分大的 \(n\) 对全部单位目标都存在相应的读出。`SharedClosure` 允许选择一个足够大的窗口和任一实范数。下界对所有容得下程序和目标的窗口及所有范数均成立，上界有共同精确程序，故此处选择哪种范数都不改变成本。

[MenuGap](../StructureCompetition/ThreeShared/MenuGap.lean#L30-L53) 和 [strict_error](../StructureCompetition/ThreeShared/Nested.lean#L31-L47) 的关键结论是对每个 \(m\ge6,\ d\ge2^m\)、实范数 \(N\)、整数 \(j>0\)，有
\[
 \exists \epsilon>0\;\forall (S_1,\ldots,S_j)\;
 \exists p\in X_m,\ N(p)=1,\quad
 \forall i,\ \forall q\in S_i,\quad N(p-q)>\epsilon .
\]
这里 \(S_i\) 是任意实际 \(m\) 门程序的全读出空间。取 \(\epsilon\) 为 [normWidth](../StructureCompetition/SharedReadout/Norms.lean#L20-L43) 的一半，允许它随 \(m,d,N,j\) 改变。覆盖单位球面的菜单必须先选定，各目标可自由选择菜单中的编号和线性读出。`adaptive` 的等式直接针对环境欧氏范数，`individual` 和 `adaptive_any_norm` 进一步给出每个目标在任意范数下取 \(q=p\) 的实际程序。没有宣称存在独立于菜单长度的同一正数。

## 二、两个延拓与实际程序

[Flag](../StructureCompetition/ThreeShared/Flag.lean) 的 \(L=X^4,\ H=X^8+X^6+X^3,\ T=HL,\ R=H+X^2+X\) 与原稿一致。四门得到 \(V=\langle1,X,X^2,L,H,T\rangle\)，其中第三门可用 \((L+X^2-X)(L+X)\) 加上旧列 \(X^2\)。令 \(A=T^2-R^2/4,\ G=TR+LX^2\)，则 \(W=V+\langle A,G\rangle\)。各主元次数是 \(0,1,2,4,8,12,20,24\)。

- 有限延拓在 [FiniteFlag](../StructureCompetition/ThreeShared/FiniteFlag.lean) 中定义 \(Y=AG,\ N=TY,\ K=W+\langle Y\rangle,\ J=K+\langle N\rangle\)，新次数依次为 44、56。\(Z=AH\) 有次数 32，六门可得且 \(Z\notin J\)。共享门数上界依次为 7、8、9。
- 无限延拓在 [Tower](../StructureCompetition/ThreeShared/Tower.lean) 中令 `extra i` 为 \(GTH^i=P_{7+i}\)，首一次数 \(32+8i\)。`targets m` 取 `tower (m-6)`，`targets_mono` 证明嵌套。维数由严格递增的次数给出。这里 \(X_7\) 与 \(K\) 不同，\(X_8\) 与 \(J\) 也不同。

逐目标构造在 \(m=6\) 用 [PencilSelection.Individual](../StructureCompetition/PencilSelection/Individual.lean)。[Crossing](../StructureCompetition/PencilSelection/Crossing.lean)、[Polar](../StructureCompetition/PencilSelection/Polar.lean)、[Coordinates](../StructureCompetition/PencilSelection/Coordinates.lean) 将六坐标乘积的剩余方程化为小参数 \(w\) 下的实根问题。在 \(w=0\) 时方程为 \(z+ht=0\)，本例 \(h=1\)，重建分母 \(1-ptw^2=1\)。用变号及连续性取 \(w>0\) 且分母非零，未要求 \(p\ne0\)。[Square](../StructureCompetition/PencilSelection/Square.lean) 先以子空间乘积归纳，把 \(U^2\) 的任意元素模 \(V\) 化为一个真实乘积，再把 \(V^2\) 的任意元素写为 \(aT^2+TB+C\)。当 \(a=0\) 时两个首一十二次乘积作差，当 \(a\ne0\) 时除以 \(a\) 归一后取两个对称乘积的平均。两个分支都保留 \(V\)，同时覆盖零目标和低次目标。

对 \(m=6+k,\ k\ge1\)，[Joint](../StructureCompetition/ThreeShared/Joint.lean) 使用
\[
 B=(R-X)(T/2+R+X+L),\quad C=(R+X)(T/2-R+X),\quad F=T-(R+X)/8.
\]
直接展开得 \(G=B+C-T,\ A=TF+(C-X^2)/4\)。六门程序至此已可用 \(G\)，第七门 \(TF\) 给整个 \(W\)。此后逐次乘以 \(T\) 或 \(H\) 得到各新增列，共需 \(m+1\) 门。对于单一目标写成
\[
 v+bG+aA+Tq,\qquad q\in\langle G,GH,\ldots,GH^{k-1}\rangle .
\]
[ThreeShared.Individual](../StructureCompetition/ThreeShared/Individual.lean#L53-L95) 用 \(k-1\) 门作 \(z\mapsto zH+cG\)，末门计算 \(T(q+aF)\)，免费读出 \(v+bG+a(C-X^2)/4\)。总成本 \(6+k=m\)，包括所有高位系数同时为零的情形。此处直接计算指定空间的成员，未引入混合 Horner 的一般全次数命题。

## 三、从球面误差到同一条收敛的旗

[SharedReadout.Optimize](../StructureCompetition/SharedReadout/Optimize.lean#L121-L146) 的 `width_zero_iff` 将零宽度化成某个极限空间包含目标。[Grass](../StructureCompetition/SharedReadout/Grass.lean#L111-L127) 用正交投影算子间距离小于 1 保持维数。对不足 \(m\) 门的程序，维数上界已严格小于 \(m+2\)。在恰好 \(m\) 门时，包含迫使等于目标，并可选同维的逼近程序。[Trace](../StructureCompetition/ThreeShared/Trace.lean#L41-L68) 的前段、后段维数界迫使每个前缀维数恰为 \(i+2\)。

[Projection](../StructureCompetition/ThreeShared/Projection.lean) 和 [Compact](../StructureCompetition/ThreeShared/Compact.lean) 对所有层的投影取同一子列，得到各层实际程序、相邻的一次真乘法、各层逐系数极限的包含关系 \(\lim S_i\subseteq X_m\)，以及下界 \(\dim\lim S_i\ge i+2\)。后两项结合次数界足以确定所需极限。未分别选择不兼容的子列。由 [Forced](../StructureCompetition/ThreeShared/Forced.lean) 的低次条件，第二、三、四层极限依次是 \(E=\langle1,X,X^2,L\rangle,\ U=E+\langle H\rangle,\ V\)。第一层满维时就等于全部二次及以下的空间。

[Quartic](../StructureCompetition/ThreeShared/Quartic.lean) 用趋于 \(X^4\) 的第二层读出的第四项归一，减去二次及以下部分，得 \(Q_n=X^4+\tau_nX^3,\ \tau_n\to0\)。[Normal](../StructureCompetition/ThreeShared/Normal.lean) 对趋于 \(H,T\) 的生成元只使用极限首项超过前一层次数界，分别推出它们确实扩张了旧空间。逼近 \(T\) 的列仍可有次数 13 到 16 的项。这里未对活动数据强加固定前缀的规范形。

## 四、两个平方空间与交空间

[Sequence](../StructureCompetition/PencilSelection/Sequence.lean) 逐个系数求极限，乘法的每项只有有限卷积。[Stability](../StructureCompetition/PencilSelection/Stability.lean) 对已跟踪的投影 \(P\) 和新列 \(p\)，取 \(p-Pp\) 在极限非零的一行定义对偶坐标，再更新投影。[Pivots](../StructureCompetition/PencilSelection/Pivots.lean) 和 [RowTable](../StructureCompetition/PencilSelection/RowTable.lean) 据此同时控制独立性、维数和移动坐标。对系数可能发散的线性组合，先投影整个收敛输入，再取极限。

[Rank](../StructureCompetition/PencilSelection/Rank.lean#L49-L85) 中的 `square_step` 使用 \(1\in S\) 和 \(f\in S^2\)，故 \(f\ne0\) 时 \(S^2\cap fS\) 至少含一条直线。依次得到前四层平方维数上界 \(5,8,12,17\)，第五层为 23。[Moving](../StructureCompetition/PencilSelection/Moving.lean)、[Middle](../StructureCompetition/PencilSelection/Middle.lean)、[Fourth](../StructureCompetition/PencilSelection/Fourth.lean) 和 [Fifth](../StructureCompetition/PencilSelection/Fifth.lean) 构造达到上界的独立列。次数冲突处有
\[
 TL+TX^2-H^2=-HX^3
\]
提供次数 11 的主元。独立列已达上界，所跟踪的子空间最终等于整个活动平方空间。固定 \(V^2\) 的 17 个主元次数经有理消元复得
\[
 0,1,2,3,4,5,6,8,9,10,11,12,13,14,16,20,24 .
\]
令 \(S_5=V+\langle A\rangle\)。[FifthSquare](../StructureCompetition/ThreeShared/FifthSquare.lean) 的平方空间另增 \(25,26,28,32,36,48\) 六个主元，对应 \(AX,AX^2,AL,AH,AT,A^2\)。这一层的活动空间等式只在已能逼近 \(A\) 后调用。

[FiniteFlag](../StructureCompetition/ThreeShared/FiniteFlag.lean#L53-L62) 利用 44、56 两个缺失次数。[Mismatch](../StructureCompetition/ThreeShared/Mismatch.lean) 和 [Intersection](../StructureCompetition/ThreeShared/Intersection.lean) 对无限族先去除所有高于 48 的项，随后用
\[
 P_9-A^2=X^{46}+4X^{44}+O(X^{43}),\qquad
 P_7-AR-A/4=\tfrac14X^{22}+\tfrac12X^{20}+O(X^{19})
\]
排除次数 48 和 32 的组合，次数 40 本身也缺失。首一归一由相应非零标量保证。独立用稀疏有理多项式从高次向低次消元，以 \(\dim A+\dim B-\dim(A+B)\) 算得 \(S_5^2\) 与 \(K,J,X_9\) 的交维数逐个都是 8。对任意后续层，次数超过 48 的列无法抵消。故所需交空间恰为 \(W\)。

## 五、第五方向的唯一性和第六门的全部输入

[Readings](../StructureCompetition/PencilSelection/Readings.lean)、[Center](../StructureCompetition/PencilSelection/Center.lean) 和 [Observed](../StructureCompetition/PencilSelection/Observed.lean) 在旧空间上取零，观测十个商坐标，并把 \(X^3\) 的读数置零。每个乘积的两个因子均为 \(T,H,Q,X^2,X,1\) 的任意实线性组合。常数项与旧列相乘仍可由旧列读出。移动的 \(HQ\) 交叉系数保留为两个方程共用的未知数。不能在逼近阶段直接设 \(HQ=T\)。

[Eliminant](../StructureCompetition/PencilSelection/Eliminant.lean#L47-L115) 写两式为 \(m a_i z^2+b_i z+c_i=0\)。公共根必使
\[
 (a_1b_2-a_2b_1)(b_1c_2-b_2c_1)-m(a_1c_2-a_2c_1)^2=0.
\]
代回两式即得此必要条件，无须除以 \(m\)。在极限处取 \(v+aA+bG\) 且 \(v\in V\)，则 \(m=a\)。记 \(D=a^2+b^2\)，两组三元组化为 \((-2,-2D,2bD)\) 与 \((0,-2D,0)\)。代回得 \(16bD^3\)，实零点必有 \(b=0\)。这一七次式提供原稿两条五次测试在当前证明中所需的排除结论。它只作为必要条件使用，对 \(a=0\) 和零方向也有效。额外逐项检验了整数 \(-5\le a,b\le5\) 的 121 组代入。

由 [Pair](../StructureCompetition/ThreeShared/Pair.lean) 和 [Prescribed](../StructureCompetition/ThreeShared/Prescribed.lean)，第五层极限先落在 \(V^2\) 与目标的交中，再由 [Unique.fifth_subset](../StructureCompetition/PencilSelection/Unique.lean#L31-L45) 收至 \(S_5\)。维数下界 7 使其等于 \(S_5\)。第六层极限随之落在 \(S_5^2\) 与目标的交中，维数下界 8 使其等于 \(W\)。这样可在同一子列选 \(p_n\to A\) 和 \(q_n\to G\)。

[Gate](../StructureCompetition/PencilSelection/Gate.lean) 保证 \(p_n\) 最终是第五层的真实扩张方向，且模第四层为一个乘积。[Delete](../StructureCompetition/PencilSelection/Delete.lean) 构造保持整个活动第四层平方的线性映射 \(\pi_n\)，去除
\[
 p_n^2,\ p_nT_n,\ p_nH_n,\ p_nQ_n,\ p_nX^2,\ p_nX.
\]
它作用于 \(q_n\) 后仍收敛至 \(G\)。[Sixth](../StructureCompetition/PencilSelection/Sixth.lean#L25-L68) 明确展开任意两因子 \((u+b p_n)(v+d p_n)\)，其中 \(u,v\) 在活动第四层。映射保留 \(uv\)，交叉项只可能留下 \(p_n\) 的标量倍数。旧读出也允许含 \(p_n\)。故存在实数 \(c\) 使 \(\pi_n q_n-cp_n\) 模第四层为一个乘积。映射只用于反证，无须程序额外执行投影。

[Spread](../StructureCompetition/PencilSelection/Spread.lean) 与 [Line](../StructureCompetition/PencilSelection/Line.lean) 对 \(p_n+t\pi_nq_n\) 得到次数至多七的消元式，其系数趋于 \(16t(1+t^2)^3\)。由于 \(p_n\) 本身符合乘积条件，常数项最终严格等于零。除去 \(t\) 后，[Isolation](../StructureCompetition/PencilSelection/Isolation.lean#L47-L83) 对余下七个系数各取误差至多 1。对全部实 \(t\) 都有 \(|t^i|\le(1+t^2)^3\)（\(0\le i\le6\)），所以余式至少为 \(9(1+t^2)^3>0\)。当 \(c\ne0\) 时取 \(t=-1/c\) 即矛盾，涵盖无界 \(c\) 及趋零的非零 \(c\)。当 \(c=0\) 时用 \(G\) 方向的消元值 16 单独排除。[Chosen.no_second](../StructureCompetition/PencilSelection/Unique.lean#L47-L72) 中的量词顺序是最终对全部 \(c\) 同时成立。由此 [no_flag](../StructureCompetition/ThreeShared/Nested.lean#L13-L29) 的输入全部由实际程序和极限推出。

## 六、范围和指纹

- [Low](../StructureCompetition/PencilSelection/Low.lean)、[Marks](../StructureCompetition/PencilSelection/Marks.lean)、[Simultaneous](../StructureCompetition/PencilSelection/Simultaneous.lean) 的低次修补、两标记插值和三门共同读出与上述角色相容。[Directional](../StructureCompetition/PencilSelection/Directional.lean)、[Readout](../StructureCompetition/PencilSelection/Readout.lean) 和 [Families](../StructureCompetition/PencilSelection/Families.lean) 中涉及特定标记选择、选择卫式或排除 Grassmann 闭包的额外条件未被当作无条件输入。[Coefficients](../StructureCompetition/PencilSelection/Coefficients.lean) 的固定 65 维窗口及高门数输出先与次数至多 64 的子空间求交，仅用于其自身的族。无限延拓走的是全窗口 `family d m`。
- [SharedReadout.Norms](../StructureCompetition/SharedReadout/Norms.lean#L118-L122) 由单空间正宽度和有限维范数等价得到任意固定正长度的严格正下界。\(K,J\) 的单目标低预算球面逼近及 THIRD-DROP 内点结论尚需独立的证明。独立展开 \(Z,Y,N\) 的六项首部依次为 \((1,0,3,0,3,3),(1,0,4,0,6,4),(1,0,5,0,10,5)\)，这项算术核验本身不能推出内点。第 2 节的双输出距离、第 4 节的邻域和规则性、单个多项式的最低精确成本均未计入本项。
- 以下指纹仅取 `ThreeShared.Nested` 的导入闭包（含自身）在所列目录内的 Lean 源码。用文件名到源码 SHA-256 的字典，源码换行归一为 LF，文件名排序，紧凑 JSON 编码后再取 SHA-256。

| 目录 | 文件数 | SHA-256 |
|---|---:|---|
| `PencilSelection` | 34 | `d31c54f3d8d0be1f732f97edfbce1d2b084638adea994da09637586674de40cc` |
| `ThreeShared` | 20 | `1e8438594a67de59f5441ed6926906322c6a6263ce2ef9ef7fbf45e2830e5f0c` |
