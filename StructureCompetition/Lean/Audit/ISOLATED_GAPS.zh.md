# 第十章　孤立缺口比较模型

固定原稿 [ISOLATED-GAPS.md](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/StructureCompetition/ISOLATED-GAPS.md)。命名空间 `StructureCompetition.IsolatedGaps`。比较模型的最后向量由折叠式给出，其低位可自由设置。它与真实程序共用前缀及高位等式。本模型中的漏点不能用来判定 $d(6),d(7),d(8)$。

## 第一批　真实前缀和式 (1)–(3)

四个模块 32 个具名目标。按文件名升序将各文件的 `sha256sum` 行串联再取 SHA-256 得 `f4b5cd30a154f71e03e7dfe9f89de18f531bd878c3ae4ec819538e1d69628dcb`。

- [Levels](../StructureCompetition/IsolatedGaps/Levels.lean) 的层号依次对应 $k=3,4,5$、预算 $m=k+3$、次数 $n=12k-4$。从 $1,X$ 的线性张成空间起，真实旧空间 $B$ 用 $m-1$ 个乘积得到。第六个旧空间也可用两次平行乘积 $T^2,T(T+H)$ 得到。最后取真实乘积 $H^kL^{k-1}$ 的扩充版本有 $m$ 步程序。
- [OldSpaces](../StructureCompetition/IsolatedGaps/OldSpaces.lean) 给旧空间的最高次数上界 $20,24,44$ 和精确维数 $m+1$。添任意恰 $n$ 次向量后维数恰 $m+2$。
- [Head](../StructureCompetition/IsolatedGaps/Head.lean) 对实际乘积读出二、三、五次下降行。第五个对数坐标为 $g-z\beta$，其余项不得从原多项式中删去。
- [Prefixes](../StructureCompetition/IsolatedGaps/Prefixes.lean) 的 `normal_head` 同时覆盖两个符号，`zero_head` 处理第三行下降为零，`arbitrary_drops` 给出 §5 中可任意指定三个下降行、八次因子五个自由标量的真实程序。

本批只验到前缀与高位约束。式 (4) 及以后的覆盖和误差另立证明。

## 第二批　规范化坐标与按指定次数提升

入口 [Bounded](../StructureCompetition/IsolatedGaps/Bounded.lean)。前 27 份源的文件名清单摘要为 `b868441fd8d2e8c6e36d3b7838d6142697632a3abdc9a045ca3a22023b21a53b`。本批的原稿、量词、内核和复现证据见[独立数学审查](ISOLATED_GAPS_REFEREE.zh.md)和[独立盲审](ISOLATED_GAPS_BLIND.zh.md)。

1. 对实际的 $B$ 按主元从高到低消去。消去结果唯一，商空间相等当且仅当余项相同。$n-5$ 行高于所有旧主元，故折叠使用的 $g$ 能从目标本身读出。初始数据取补空间内次数至多 $n-4$ 的任意实多项式 $b$。有限和平方范数保留 $0$ 到 $n-4$ 的全部项，在主元位置系数为零。
2. [Families](../StructureCompetition/IsolatedGaps/Families.lean) 中 `family_iff` 使用整个最终空间。每个符号下，$b$ 与旧读出由首一目标唯一决定，折叠标量至多有两个值。式 (5) 的两个不等式均为严格不等式，等号对应 $s_0=0$ 的真实读出。其交要求 $g^2+4(m-m_*)^2<1$。反向用 $z=3$、低位全零的目标。由此存在联合缺口当且仅当 $|m-m_*|<1/2$。每个单符号族单独都不稠密。
3. [Adjoin](../StructureCompetition/IsolatedGaps/Adjoin.lean) 从任意两个旧空间元素相乘及自由读出，证明指定次数的上升只能用旧最高次数与 12 次。中心和第三下降行保留，非零规范切片第一次提升的第二下降行等于 $-z^2-a$，连续两步等于 $-2z^2-z-2a$，均严格负。中间 44 次的读出允许非首一，按非零首项缩放后进入同一空间。
4. [OpenMiss](../StructureCompetition/IsolatedGaps/OpenMiss.lean) 对所有规范坐标给出多项式成员测试、闭性和开球缺口。[Meet](../StructureCompetition/IsolatedGaps/Meet.lean) 用主元下两行证明两个旧空间交集恰为 $E=\langle 1,X,X^2,X^4\rangle$。取 $z∈[2,4],g∈[-1,1]$，对去掉 $E$ 后的系数单位球用紧性，得到两投影的联合一致下界，推出规范化活动坐标有界。

## 第三批　任意两步真实乘法的例外集

扩展至 [Exception](../StructureCompetition/IsolatedGaps/Exception.lean) 共 43 份源，摘要为 `cd555256fbc4ba3f87d534c4447e13e1269590e42ac160ebb1817ac59b174396`。独立编译本包，严格核对 289 个具名目标。复核时对 308 模块的导入闭包扫描 5,095 个常量，重放本包 43 个模块及入口、公理文件。本包对应 759 个常量，其中 596 条为定理常量。

[Prepared](../StructureCompetition/IsolatedGaps/Prepared.lean) 放宽起始数据，保留两种第三下降行、旧前缀与非主元条件，解除式 (4) 对 $z$ 的限制。每个原始 `Basic` 状态都在其内，故从该扩大集合证明薄性足以控制原模型所有两步延长。本批未主张两种误差的正值相等。

- 初始 32 次状态只需记录 23 个实标量。若第一步升到 64，则重复乘积抵消后至多 52，若再把 64 与非常数相乘则超过 64，均不能得到 56。排除冗余门后，[Table](../StructureCompetition/IsolatedGaps/Table.lean) 证明新主元只能为 $52,44,36,28,24$，两次乘积的输入合计至多再用 21 个标量。
- 最紧的一项由 [DropTwentyFour](../StructureCompetition/IsolatedGaps/DropTwentyFour.lean) 验证。若 20 与 12 相乘后的 32 次首项抵消到 24，第 28 行也必须抵消。在十二次输入中去掉八次主元列后，由已记录的乘积第 28 行唯一恢复该列权重。
- 不固定最终首项，全部读出至多再需 10 个标量。仿射输入变换加 2 个，共至多 56，低于 57 维普通系数空间。用域的代数独立秩得所有这些输出都代数相关。
- 可达输出的半代数性由变动寄存器测试和第七章实投影得到。代数独立向量的稠密性给出空内部，再由有限符号测试提取单个几乎处处非零的多项式，消去整个例外集闭包。因此 `unrestricted_thin` 同时控制闭包、测度和内部。
