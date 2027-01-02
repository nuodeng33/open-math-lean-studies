# 去掉零系数一　各个坐标面仍用同一份 Cayley 对应

本组沿主册 1774–1779。$S$ 是 $d\ge2$ 维光滑连通复射影簇，取该处的高次 $L$、$B=H^0(S,L^2)$、$N=\dim B-1$、$N$ 枚一般行。写 $h=c_1(L^2)$。必要时先加高，使 $N\ge d+4$。系数除特别说明外取有理数。记
$$
  W=(\mathbf P^1\times\mathbf P^1)-\mathrm{diag}
           =\{\delta(y)=1\}\subset\mathbf A^3,\qquad
  \eta=c_1(\mathcal O(0,1))-c_1(\mathcal O(1,0)).
$$
对 $I\subseteq[N]$，$m=|I|$，取
$$
 \begin{aligned}
       Y_I &= W^I,\\
       U_I &=\{(y,x)\in Y_I\times\mathbf P^N:x(l_i(y_i))=0,\ i\in I\},\\
       V_I &=\{(y,[c])\in Y_I\times\mathbf P^{m-1}:
                                      \sum_{i\in I} c_i l_i(y_i)=0\},\\
       \Delta_I&=\bigcap_{i\in I}\Delta_i\ \subseteq\mathbf P^N .
 \end{aligned}
$$
只用非空 $I$。全体标号时省下标。$e_I$ 是各位置取反号的有理投影，在 $V_I$ 上变号时同时改 $c_i$ 与 $y_i$。下述构造所用的一般行只须在主册 1774–1775 的条件之外再要求每个 $|I|=N-1$ 的 $\Delta_I-S$ 维数至多一。这按 1774 第一段对 $N-1$ 枚独立参数的同一计数成立。

## 一　全非零位置的补集

记 $V^\circ=\{c_1\cdots c_N\ne0\}\subseteq V$。$V-V^\circ$ 是简单正规交叉除子，允许个别交为空。事实上在每个 $I$，$U_I$ 的 $m$ 份微分仍然独立，理由正是主册 1777 第一节的逐行检验。于是 $U_I$ 光滑、维数 $N+m$，$V_I$ 由主册 1778 第一节的对偶关系判别光滑、预期维数 $3m-N-2$，预期负时必为空。$\bigcap_{j\notin I}\{c_j=0\}$ 概形上即 $V_I\times W^{[N]-I}$，非空时维数 $N+m-2$，在 $V$ 中余维 $N-m$。各次交光滑且预期维，故各个局部参数的独立性成立。若某个 $\{c_j=0\}$ 不连通，可对每个分量自身作此论证。

## 二　只对原来一档和单删一档作比较

记
$$
                0<p<d,\qquad a=N-d+p,\qquad q=2a-2,
                  \qquad s=2d-2p .
$$
在 $m=N,N-1$ 两层中，按主册 1779 的两份 Cayley 对应，得到一对实际逆
$$
       C_I:e_I H^{q-4(N-m)}(V_I)
                     \xrightarrow{\sim} e_I H^{2a-2(N-m)}(U_I),
                                                                    \tag{1}
$$
略去随次数的 Tate 扭转，左侧扭 $-(N+1-m)$。取法是从 $V_I$ 端先 $j_*q^*$ 送入
$$
            H_I=\{\textstyle\sum_{i\in I} c_i x(l_i(y_i))=0\}
                  \subset Y_I\times\mathbf P^N\times\mathbf P^{m-1},
$$
再用 $U_I$ 端的 $q_*j^*$；这里 $q$ 在推拉符号中指投影。整个箭头不另乘号，取逆时补主册 1779 的两枚单位号。

核对开部普通项。$H_I$ 上总次为 $q-4(N-m)+2N$。$Y_I$ 中的反号项只是 $2m$ 次，故余下两射影位置指数和是 $a-1-(N-m)\le m-2$。第一遍指数范围为 $0,\ldots,N$ 和 $0,\ldots,m-2$，第二遍为 $0,\ldots,N-1$ 和 $0,\ldots,m-1$，恰给同一批普通类。故 (1) 是几何同构，两个方向均保留代数类。

## 三　坐标 Gysin 变成普通限制

取 $I=[N]-\{j\}$，令
$$
        b:V_I\times W_j\to V,\qquad k:U\to U_I\times W_j
$$
分别为 $c_j=0$ 及增添第 $j$ 行方程的包含。对 $e$ 部分有
$$
              C\,b_* = k^*(C_I\otimes 1)                              \tag{2}
$$
作为从 $H^{q-2}(V_I\times W_j)$ 到 $H^{2a}(U)$ 的映射。这里 $W_j$ 的反号只在二次且由 $\eta_j$ 生成，故右侧正用 (1)。

确实两张超曲面之间有超平面包含 $H_I\times W_j\hookrightarrow H$。从 $V_I\times W_j$ 端先推到 $V$ 再作 $j_*q^*$，与先按较小超曲面作 $j_*q^*$ 再从该超平面推入严格相同，因为这一步用的是同一张 $\mathbf P^N$ 外乘及嵌入推前复合。再向 $U\times\mathbf P^{N-1}$ 限制时，超平面方程 $c_j=0$ 只用自由的射影位置，故两张光滑子簇在 $H$ 中横截。所得就是先限到 $U\times\mathbf P^{N-2}$ 再沿射影超面推前。最后积分 $\mathbf P^{N-1}$ 只相当于积分 $\mathbf P^{N-2}$。其底上的限制是 $k^*$，证得 (2)。这里特意不将 $V_I$ 的 Gysin 也当作 $U_I$ 侧的 Gysin；两边相差的是普通限制。
