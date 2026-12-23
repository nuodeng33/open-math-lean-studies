# 第七章　从有限族兼容标记到参数空间的坐标图

作者自检。`StructureCompetition.Intrinsic.MarkProvider` 的 `bounded_of_mark` 将 `Triangulation.CanMark (SemiGeometry.Model n)` 化为 `BoundedProvider P n`，承接 `PROPER-CORE.md` §2 开头的有界化。

在同一个坐标空间中同时标记参数像、第一子集的像和第二子集的像，共三项。子集可空、相等或不相交。三者有界性由参数像的有界性给出。有限复形上的连续单射从紧空间进入 Hausdorff 空间，故为嵌入。把参数像由该逆映射拉回，嵌入性由复合等于原坐标映射得到。

逆图的精确条件是新坐标在复形内，送回旧坐标后命中旧参数像。核验用到复形上的单射性。对每个标记，把所有实际出现过的支撑最大顶点组成一个集合。`FlagRealization.marked` 保证同一最大顶点的任意两点满足相同的三个标记条件，由此逐一得到源、好点、稳健点三条像等式。无须在空参数空间取基点。

本桥接定理未给出 `CanMark` 自身的构造。作者验证中使用 `Triangulation.Realization` 文件摘要 `1eb8fdb1b350ff15447c3a5a644afac0beee15eac9ebf3766d35def4f959cc06`，先行 99 源保持原样。原生 Lean 4.37.1 严编闭包 169 个模块，使用 `--trust=0`、`-DwarningAsError=true`、`-DautoImplicit=false`、`-DrelaxedAutoImplicit=false`。新增模块 `leanchecker -v` 重放通过，五个具名证明公理均为三个标准公理的子集。按文件名序写小写 SHA-256、两个空格、文件名和 LF，100 源清单摘要为 `a6a4480c082582179f929fc7b1032a43eead9a7dde718c92bbb3d515bd9bc28c`。
