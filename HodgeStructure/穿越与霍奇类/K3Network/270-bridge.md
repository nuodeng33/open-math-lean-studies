# 配对片提升和幂等分块的 Lean 核验范围

环境为 Lean 4.37.1 及 mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf。见 [BridgeAudit](./BridgeAudit.lean)、[证明项路径](./BRIDGE-PATHS.txt)、[重编脚本](./bridge-replay.py) 及[原始记录](./BRIDGE-VERIFIED.txt)。共八份本地模块，二十份定理，允许公理仅 propext、Classical.choice 与 Quot.sound。路径检查从六份终端定理检查至其余十四份。单线程信任级别零重编、全体公理及证明项路径、局部模块重放与 leanchecker --fresh 均通过，八份源码与路径检查器的九个哈希已读回逐一核对。

## 一　[268](./268-pair-update.md) 的单位更新

[KSBridge.ambient_update](./BridgeAmbient.lean) 在任意交换局部环成立，允许任意有限对数及任意有限辅助方向。$c_i,d_i$ 是单位，$x_i,y_i,g_j$ 落于极大理想，令 $z_i=c_ix_i+d_i y_i$。输入为一枚单位 $b$ 以及
$$
                b^2-\prod_i c_i d_i
                       =\sum_i t_i z_i+\sum_j l_jg_j .
$$
形式化结论给出新的单位 $a_i,f_i$、新的 $h'_j$ 和一枚单位 $q$，满足
$$
\begin{aligned}
               \prod_i a_i f_i &=q^2,\\
         \sum_i(a_i x_i+f_i y_i)+\sum_j h'_jg_j
            &=\sum_i z_i+\sum_j h_jg_j .
\end{aligned}
$$
且逐对新旧和式之差均为 $\sum l_jg_j$ 的倍数。因此共同切片理想不变。最后可任意指定一对接收辅助方向，不要求这枚标号以外的其它标号存在。

[KSBridge.adjust](./BridgeAdjust.lean) 更一般地把没有辅助方向的目标换成任意同余的给定元素 $B$，每对和不变，乘积变为 $B$ 乘一个单位平方。证明同时检查部分和的可逆性和 [BridgePair](./BridgePair.lean) 的有理公式。这里没有假定目标本身可开根。

## 二　[251](./251-small-matrix.md) 的分块标架及 [255](./255-node-line.md) 的低阶投影

[KSBridge.actual_charts](./BridgeCharts.lean) 在任意结合代数上，以 $x=\alpha^l,y=\gamma^l,m=(x^2+y^2)^{-1}$ 和 $a=xyg,\ b=xyg^{-1}$ 代入，给出
$$
                       \begin{pmatrix}
                          y^2mI & a\\
                          m^2 b & x^2mI
                       \end{pmatrix}
$$
全部幂等关系、每侧一份主对角元可逆时投影到该侧的分块正逆公式。KSBridge.on_overlap 检查两侧的过渡确为原 $g$ 及其逆各乘指定标量。KSBridge.node_diagonal 核对 255 的对角幂等误差，KSBridge.node_projection 在 $uv=0$ 给完整的四个分块所需的 Seam 关系。KSBridge.split_center 核对 [269](./269-local-cuts.md) 的换元与给定平方根下的分解。

本包只核验所述代数步骤。几何局部环的构造、K 群与奇点的比较、263 的卷积及权论证、所需平方根或几何循环的存在性均未在本包形式化。
