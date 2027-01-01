# SeamProof　完全交降维与降余维的有限部分

**核验范围。** [430](./430-seam-sparse.zh.md) 中，给定每次替换的两份高阶退化、两次超平面退化的代数性运算、起点和终点的几何解释，以及 [424](./424-seam-split.zh.md) 的分裂规则后，推出任意偶维、任意多次数的形式归纳。入口为 [Seam.sparse_transfer](./SeamProof/SeamAll.lean)。尚无 Lean 中的复射影簇、退化、半稳定链、实际代数对应的存在性或一般猜想证明。

* [SeamChain](./SeamProof/SeamChain.lean) 用一份所有元素两倍为零的加法群记录行列式。对应的手证解释为，先取有限批标记行列式的自由交换群模二，再商去已代数的外乘。二次外乘有对角的满交替给出，且可由对角收回，故已代数的标记积确实构成子群。Cut 的两次给定高阶退化各附加同一个未知 b。两次 split 只给从已知输入向分裂项的一个方向，低维两份 z 各自为零，同一份超平面 t 出现两次。核验所有相消以及从锚点到最后一步。Route.finish 是由最后一张一般样本回到整份几何结论的外部输入。
* [SeamDrop](./SeamProof/SeamDrop.lean) 将实际次数 $a+1$ 写作自然数 $a$。布尔值记录首项所用固定超平面是否尚有一份外部体积。核验配对降两次、奇数实际次数到一次、任意减少方程数。Split.cut 等均为手证交付的输入。
* [SeamKeys](./SeamProof/SeamKeys.lean) 中 $n$ 表示几何维数的一半，集合 $S$ 仍用实际尺寸。仅从 $\min(d,m)$ 无界和两数为偶取出 $r=d/2+1-n$ 及 $i=m/2-1$，使 $r$ 和 $2i$ 同时足够大。Bridges 要求每个指定尺寸在此前低维结论下给出 Route 的具体数据。已核验方程重排及坐标逐一下降。
* [SeamAll](./SeamProof/SeamAll.lean) 先以上述各步骤取得各目标长度任意大的统一次数表，再对长度强归纳，整体再对维数强归纳。

**实际检查。** [核验脚本](./SeamProof/verify.py) 从临时空目录以 Lean 4.37.1、--trust=0、-j1、-DwarningAsError=true 重编。五模块、十五个定理均完成公理清单检查，仅准标准三公理；检查十四条从统一入口到其它定理的实际 proof-term 路径，五模块逐一内核回放及 leanchecker --fresh SeamAudit 通过。[原记录](./SeamProof/AUDIT.txt) SHA-256 为 7f5209bab50099220b84bac206c10296da4cb9d42b8ece31d3722170ce729eb4。
