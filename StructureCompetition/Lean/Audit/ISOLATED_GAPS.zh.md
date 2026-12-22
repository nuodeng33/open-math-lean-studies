# 第十章　孤立缺口比较模型

固定原稿 [ISOLATED-GAPS.md](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/StructureCompetition/ISOLATED-GAPS.md)。命名空间 `StructureCompetition.IsolatedGaps`。比较模型的最后向量由折叠式给出，其低位可自由设置。它与真实程序共用前缀及高位等式。本模型中的漏点不能用来判定 $d(6),d(7),d(8)$。

## 第一批　真实前缀和式 (1)–(3)

四个模块 32 个具名目标。按文件名升序将各文件的 `sha256sum` 行串联再取 SHA-256 得 `f4b5cd30a154f71e03e7dfe9f89de18f531bd878c3ae4ec819538e1d69628dcb`。

- [Levels](../StructureCompetition/IsolatedGaps/Levels.lean) 的层号依次对应 $k=3,4,5$、预算 $m=k+3$、次数 $n=12k-4$。从 $1,X$ 的线性张成空间起，真实旧空间 $B$ 用 $m-1$ 个乘积得到。第六个旧空间也可用两次平行乘积 $T^2,T(T+H)$ 得到。最后取真实乘积 $H^kL^{k-1}$ 的扩充版本有 $m$ 步程序。
- [OldSpaces](../StructureCompetition/IsolatedGaps/OldSpaces.lean) 给旧空间的最高次数上界 $20,24,44$ 和精确维数 $m+1$。添任意恰 $n$ 次向量后维数恰 $m+2$。
- [Head](../StructureCompetition/IsolatedGaps/Head.lean) 对实际乘积读出二、三、五次下降行。第五个对数坐标为 $g-z\beta$，其余项不得从原多项式中删去。
- [Prefixes](../StructureCompetition/IsolatedGaps/Prefixes.lean) 的 `normal_head` 同时覆盖两个符号，`zero_head` 处理第三行下降为零，`arbitrary_drops` 给出 §5 中可任意指定三个下降行、八次因子五个自由标量的真实程序。

本批只验到前缀与高位约束。式 (4) 及以后的覆盖和误差另立证明。
