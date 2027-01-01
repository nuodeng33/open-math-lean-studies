# 246　在一条曲线上用一个对称矩阵的余核回读完整高度

工作手证。沿 [245](./245-smooth-lifts.md)，令 $B$ 为光滑连通射影曲线。设 $Q$ 非退化，写 $\omega=\Omega_B^1$。对 $V$ 取
$$
      A=\operatorname{im}\left(\mathscr A_V\longrightarrow
                           P=F^0\overline V/F^1\overline V\right).
$$
这是秩 $h$ 的向量丛，可能与 $P$ 在边界相差一个有限余核。向量丛定义用了曲线上无挠层局部自由。按 $Q(P,P')$ 记 $P'\to P^\vee$ 的方向为 $y\mapsto [x\mapsto Q(x,y)]$。245 的中间 Higgs 态射给出
$$
                            T:A\to A^\vee\otimes\omega .
$$
具体地，先从 $A$ 的局部截面任取 $\mathscr A_V$ 提升，用联络后对 $F^0$ 取商，再与 $A$ 配对。若两提升相差 $F^1$ 项，则协变微分在开部已落在 $F^0$，由正则性知在边界仍然成立。对两枚提升的零配对求导，得 $Q(x,\nabla y)=Q(y,\nabla x)$。故 $T$ 对称。这里没有要求原变分只有相邻两种型。

## 一　矩阵有恒定根基时

允许 $T$ 的泛点秩小于 $h$。记 $A_0=\ker T$，它是饱和子丛，令 $A_1=A/A_0$，$\operatorname{rk} A_1=u$。对每一份扩张 $E$，取 241 的各片全纯提升 $s_i$，记
$$
      r_i=\beta_{s_i}\quad\text{经 }P'\to A^\vee
                  \text{ 后得于 } A^\vee\otimes\omega .
$$
差为 $T(s_j-s_i\bmod F^1)$，故 $r_i|_{A_0}$ 拼成全局截面。下文只要求这份截面为零。$T$ 泛点满秩时条件自动。否则本页不对未消掉该项的扩张作推断。

$T$ 诱导泛点可逆的对称矩阵 $T_1:A_1\to A_1^\vee\otimes\omega$。所有 $r_i$ 都落入右端。写
$$
       \mathscr T=\operatorname{coker} T_1,\qquad
       r_E\in H^0(B,\mathscr T),\qquad
       \operatorname{length}\mathscr T
                 = u(2g(B)-2)-2\deg A_1.                               \tag{1}
$$
长度由对行列式取零点次数得到。$u=0$ 时右侧视为零。

## 二　不用求解全局联络的公式

对两份这样的扩张 $E,E'$，其有理局部系统类为 $t,t'$。有
$$
 \boxed{\qquad
     \int_B Q(t,t')=
          -\,2\pi\sqrt{-1}\sum_{z\in\operatorname{supp}\mathscr T}
                      \operatorname{Res}_z\ r_i({T_1}^{-1}r'_i).
 \qquad}                                                             \tag{2}
$$
$Q$ 的 Tate 线按 241 取一份实有理基，留数指 $dz/z$ 的系数。由于 $T_1$ 对称，换片所加各项全纯，故仅用 $r_E,r_{E'}$ 的有限余核类即可。

只须证明自配对后极化。取 245 的可用光滑提升 $s$。小片上令 $w_i$ 代表 $s-s_i\bmod F^1$，再投到 $A_1$。这里系数光滑，$A\to P$ 在边界纤维上即便有核，光滑截面层上仍单，因为在稠密开部单。由可用性存在这样的 $w_i$。置 $r=\beta_s$，仍按对 $A$ 配对取得。则
$$
                   r=r_i+T_1 w_i,\qquad
              Q(\gamma_s\wedge\beta_s)=(\bar\partial w_i)\wedge r .
$$
第二式中取自然缩并。确实 $s_i$ 全纯，$s-s_i$ 局部为全纯截面的光滑组合，求反全纯导数保留在 $A$ 内；$r$ 在 $A_0$ 上为零。可先在开部计算再延拓。

在 $\mathscr T$ 的支撑之外取光滑的一形式 $r({T_1}^{-1}r)$。因 $T_1$ 全纯对称且底维为一，
$$
        d\big(r({T_1}^{-1}r)\big)
                =2(\bar\partial w_i)\wedge r
                = Q(\nabla s\wedge\nabla s).
$$
在各删点处，$r({T_1}^{-1}r)$ 与 $r_i({T_1}^{-1}r_i)$ 的差为光滑形式 $2r_i(w_i)+(T_1w_i)(w_i)$，小圆积分趋零。用 Stokes 沿删去各个小圆盘的补计算，边界定向为负，给出 (2)。

## 三　逐个重数与统一有理方向

对称矩阵 $T_1$ 在每点的离散赋值环上可通过合同换基化为 $\operatorname{diag}(u_jz^{l_j})\,dz$，$u_j$ 为单位。取赋值最小的矩阵元；若在非对角且对角上没有同阶项，取相应两向量之和使其自配对恰有该阶，因为二可逆。然后可逐一消余下同行同列项，归纳即可。于是每个 $l_j>0$ 的槽贡献长度 $l_j$，配对为
$$
        (b,c)\longmapsto
             \big[z^{l_j-1}\big]\ b c/u_j
                    \quad\text{于 }\mathbb C\{z\}/z^{l_j}.
$$
它非退化；对首项阶 $i$ 可取 $c=z^{l_j-1-i}$。这样的总留数配对在 $H^0(B,\mathscr T)$ 上也是非退化的，因每点支撑彼此独立。故所有扩张的高度矩阵秩至多为 (1) 中的长度。只看有几个点会丢掉高阶的局部负担。

例如 [242](./242-forced-adjacent.md) 的一条射影参数曲线，若有 $b$ 维的中次有理霍奇子空间，其各向量满足全部成员零限制和各曲线来源的正交性，且原簇中间配对在它上面非退化，则取一份共同分裂、共同换底产生同一 $V,Q$ 的 $b$ 枚扩张。若 $r_i|_{A_0}$ 全为零，则必有
$$
                       b\le u(2g(B)-2)-2\deg A_1 .
$$
因为高度矩阵是原配对的非零标量倍，按每行各自取一个 $r_E$ 即可。若一开始不扣除一般纤维上的曲线来源，则不需该正交性。在所有秩上，这给出一份有限的高度公式。尚未证明对任意原簇总能取到让留数全消或长度太小的参数曲线。
