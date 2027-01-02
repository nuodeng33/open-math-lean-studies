# 标记图到完整辛、正交李代数。Lean 核验范围

核 [348](./sum-lee-big.md) 的根图括号步骤及 [362](./sum-lee-bilinear.md) 所用的剪切步骤。上一层从实际曲线取根、证明张成及判断图连通性仍为手证。以下逐一给出 Lean 的输入与结论。

## 一　共同输入

[RootGroups](./RootGroups/RgGraph.lean) 中 $K$ 为任意特征零域，$V$ 为有限维向量空间，$B$ 为非退化双线性型，以 $B:V\to V^\vee$ 单射表达非退化。给任意根集 $S\subset V$，要求张成且在 $B(v,w)\ne0$ 的边下连通。路径按起点、第一个点和每次延长的端点属于 $S$ 表述，根集本身不必有限。两位矩阵记为
$$
               M(v,w)x=B(w,x)v .
$$
对称分支要求 $B(v,v)=1$ 于 $S$。用于复数上的任意非各向同性根时，先逐个除以其长度平方根，不改变张成及边。斜分支不需长度归一。

$\operatorname{Preserves}(A)$ 表示 $B(Ax,y)+B(x,Ay)=0$。因此读作李代数层面的保持。两条入口都对任意给定满足它的 $A$ 得出归属。

## 二　两个入口

[RootGroups.symplectic](./RootGroups/RgSp.lean) 取反对称 $B$，设 $L$ 为 $\operatorname{End}(V)$ 的括号封闭线性子空间，含全部 $M(v,v)$，$v\in S$。结论是 $\mathfrak{sp}(V,B)\subseteq L$。证明从括号取得相邻点的对称二位矩阵，再沿任意路径递推、双线性延到全空间。

[RootGroups.orthogonal](./RootGroups/RgFull.lean) 取对称 $B$，令 $J$ 为 $\mathfrak{so}(V,B)$ 的**非零线性子空间**，在根反射 $R_v=1-2M(v,v)$ 的共轭下稳定，$v\in S$。结论是 $J=\mathfrak{so}(V,B)$。这里甚至不要求 $J$ 对括号封闭。先由 $M(v,v)XM(v,v)=0$ 得
$$
                  M(v,v)X+XM(v,v)\in J\qquad(X\in J).
$$
对左右算子的有序对取括号时，右侧次序相反。沿路径取得任意 $(M(u,v),M(v,u))$ 的上述稳定性，再由某个 $0\ne X\in J$ 提取所有交替二位矩阵。两条最后一步都经 [RgComplete](./RootGroups/RgComplete.lean) 的有限维对偶基展式，直接涵盖满足给定斜伴随条件的所有算子，不需要外部的李代数维数计算。

## 三　实跑及界限

[复跑脚本](./RootGroups/verify.py) 在 Lean 4.37.1 按固定依赖、零信任、单线程、警告当错误从源码验证。十五模块，三十一条 theorem，三十九项声明公理核查，两入口共三十八条实际证明项依赖路径，逐模块回放与 RgAudit 全新回放通过。定义式证明 mat_apply 也在公理核查中；等式由定义计算直接约化时，不要求入口证明项另存这个等式名。[日志](./RootGroups/AUDIT.txt) 的 SHA-256 为 DEB97AD1BC9C6569A17CE7AC5959E4ED15756A3DF4458B93C5B13FD659675B7E。

没有将上述输入从实际几何重新构造进 Lean，也未涵盖 Zariski 闭包由李代数确定其连通部分、极化霍奇结构、反常层或霍奇猜想本身。
