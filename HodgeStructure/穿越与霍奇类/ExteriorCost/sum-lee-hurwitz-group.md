# 在两个互补辛空间之间添一枚剪切，只余满辛或满特殊线性

对固定椭圆上的本原单分歧盖 Hurwitz 族和任一有限平展字符 $\chi$，记 $s=2g-2$。按 [370](./sum-lee-hurwitz-twist.md)，$\dim W_\chi=s$。则在 $W_\chi$ 上的几何单值连通群是
$$
                            \mathrm{Sp}_s\quad\text{或}\quad
                                      \mathrm{SL}_s
$$
的标准作用。普通秩一扭非实的情形不在这里强行指定其中一种。属二时两者同一。

## 一　两份交叉项

只须证如下线性命题。$U,V$ 是非零复辛空间，$W=U\oplus V$。$\mathfrak g\subseteq\mathfrak{sl}(W)$ 含块对角的 $\mathfrak{sp}(U)\oplus\mathfrak{sp}(V)$，且有一枚矩阵的两个交叉块均非零。则 $\mathfrak g$ 含一份 $\mathfrak{sp}(W)$，并等于该代数或 $\mathfrak{sl}(W)$。

$\mathfrak g$ 受两份辛群的共轭作用保持。由 $(-1_U,1_V)$ 的负号投影，含有只保留所说交叉块的元。全交叉空间是
$$
           \operatorname{Hom}(U,V)\oplus\operatorname{Hom}(V,U)
                        \simeq (U\otimes V)^{\oplus 2}
$$
两份同构不可约模。以两交替型对应的伴随 $B^\dagger$ 识别两份。交叉位置若两份都在 $\mathfrak g$ 内，则全体交叉矩阵可用，括号给出两个内部全部非对角项及对角差，即得 $\mathfrak{sl}(W)$。

否则只能有一份图，且两个投影均非零，故形为
$$
                \begin{pmatrix}0&-tB^\dagger\\ B&0\end{pmatrix}
                       \qquad(B:U\to V,\quad t\in\mathbf C^\times).
$$
这恰是两型按相对系数 $1,t$ 正交和后的全部辛交叉块。

## 二　剩余对角块自动归位

对 $\mathfrak g$ 中任意一枚块对角元 $(D,E)$，与上式作括号仍在同一张图中。比较上下两块，得
$$
                   (D+D^\dagger)B^\dagger
                                =B^\dagger(E+E^\dagger)
                       \qquad\text{对所有 }B .
$$
故两边的系数为同一标量。因 $\operatorname{tr}D+\operatorname{tr}E=0$，该标量为零。因每个元都可单取其对角及交叉块，所取单图情形恰给 $\mathfrak{sp}(W)$。

在 370 已有两份辛群，秩一幺幂减单位的对数即差本身，整数幂的稠密性给出所需李代数元。行列式仅有有限像，故可用上述结论。连接分支采用 [369](./sum-lee-hurwitz.md) 相同的 Hurwitz 连通定理，不同字符可用自己合适的拓扑基点检查。
