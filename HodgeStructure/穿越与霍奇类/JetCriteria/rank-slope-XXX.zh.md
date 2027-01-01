# 同一张结式拉到完全交，只允许预定的全部方向

工作手证。沿 [XXVIII](./rank-slope-XXVIII.zh.md)，给定 $X,H,p,W,i:W\to X$ 和有限多份整 Weil 除子 $D_1,\ldots,D_r$，$r\ge1$。记 $W^o=W_{\rm reg}$，$h=\dim W\ge2$，$D_0=-\sum_{i=1}^r D_i$。用 [XXIX](./rank-slope-XXIX.zh.md) 的 $V_j,B,R,T,\Lambda$，要求 $d\ge\max(8,h+1)$。取 $N$ 足够大，令
$$
 A_j=NH+D_j,\qquad
           \gamma_j\in H^0(W,\mathcal O_W(A_j))\otimes V_j
$$
为一般元。$\mathcal O_W(A_j)$ 按秩一反身层理解。因整体生成，$\dim V_j=d^r>h$，在 $W^o$ 没有整行全为零的点，故得到态射
$$
                \varphi:W^o\longrightarrow B,\qquad
                    \varphi^*\mathcal O_{B,j}(1)=\mathcal O(A_j)|_{W^o}.
$$
$R$ 的多齐次方程代入 $\gamma$ 后，因 $\sum_j D_j=0$，得 $W^o$ 上 $M(r+1)NH$ 的截面。它在 $W$ 上唯一延拓，且 $N$ 足够大时可由 $X$ 的方程限制而来。记其零概形为 $Z$。

## 一　几何形状

在 $W^o\times T$ 中，令 $G$ 为 $\gamma_j$ 给出的 $r+1$ 份方程的零概形，相对于 $T$ 每条方程均为 $(d,\ldots,d)$ 次。它就是 $\varphi^*\Lambda$，一般时为光滑的 $h-1$ 维完全交。详细说明一般性。$\gamma$ 的所有系数独立，在固定 $W^o$ 点能任意取值，因此去掉整行零值的开部后，参数与 $W^o$ 的积到 $B$ 的总求值光滑。由维数计算和泛光滑性，$\varphi$ 可同时横截 XXIX 的所有好层，并将 $B$ 及 $\Lambda$ 上的例外集在相应拉回中均控制为至少余维二，即在 $W^o$ 维数至多 $h-3$，在 $G$ 也至多 $h-3$。在 $\Lambda$ 一侧所用的是总求值沿 $\Lambda\to B$ 换底仍光滑。$Z$ 不是整张 $W$，因可固定一点评价到 $R$ 外。$Z$ 非空，由其线丛丰沛，且不可能全落在 $W-W^o$，故 $G$ 非空。各光滑及横截要求只用有限多次一般选择。

记 $q:G\to W^o$，以 $\mathcal O_T(\mathbf1)$ 表各因子一次。关键是
$$
 H^0(T,\mathcal O_T(\mathbf1))
          \ \xrightarrow{\sim}\ H^0(G,\mathcal O_G(\mathbf1)).       \tag{1}
$$
左边维数 $2^r$。以 $-l$ 为 Koszul 的位置。扭 $\mathcal O_T(\mathbf1)$ 后，$l\ge1$ 的每项为若干
$$
     \mathcal O_{W^o}(-\sum_{j\in J}A_j)
                              \boxtimes\mathcal O_T(1-ld,\ldots,1-ld),
     \qquad |J|=l .
$$

$T$ 方向只有第 $r$ 次上同调。对 $l=r$，前因子没有全局截面，因正规延拓至相应反身层后是固定反身层的任意充分负扭。可把此固定层嵌入有限份正扭直和验证。对 $l=r+1$，前因子为 $\mathcal O_{W^o}(-(r+1)NH)$，和 XXVI 一样 $H^0,H^1$ 都为零。故所有 $l\ge1$ 的项在总次数 $-1,0$ 都为零，给出 (1)。

$\mathcal O_G(\mathbf1)$ 由直线丛的全局截面生成；还需排除 $G$ 的若干分量分别只使用其中一部分截面的情形。为此同样直接对**不扭的** Koszul 列计算。此时 $T$ 因子是 $(-ld,\ldots,-ld)$，仍仅有第 $r$ 次。上段原样给出
$$
      H^0(G,\mathcal O_G)=H^0(W^o,\mathcal O_{W^o})=\mathbb C.
$$
光滑性于是给出既约性。$G$ 映到 $Z$ 在 $W^o$ 上的部分，且在单根光滑处为同构。$W-W^o$ 余维至少三，$Z$ 本身又是 Cartier 除子，故 $Z$ 既约约化。这同时验证了 $X$ 上的 $p$ 份方程给正则列。

## 二　全部允许分子

由横截，$Z$ 的余维一点只有光滑、普通结点和普通尖点三型；$q$ 在去余维至少二后是正规化。尖点的参数正是某个 $v_i/u_i$，在 $G$ 上为一次局部参数。这由 XXIX 的坐标消元在横截换底后得到。

于是对 $\mathcal I_Z^bJ=0,\ bj\le m$ 的层和箭头，如 XXVI 最后一节，其第 $j$ 个读数的泛点分子 $f$ 无法有其它极点，尖点也至多一阶。故 $f\prod_i v_i$ 延成 $\mathcal O_G(\mathbf1)$ 的全局截面。式 (1) 表明
$$
          f\in\sum_{I\subseteq\{1,\ldots,r\}}
                             \mathbb C\,\prod_{i\in I} z_i.          \tag{2}
$$
式 (2) 仅为上界，不假定每个乘积已能由一份实际三次零箭头给出。

## 三　拉回的普通像

用 XXIX (1) 的主部，经 $\varphi$ 拉到 $W^o$，再取 XXVII 第二节的相干 Gysin。此处只从 $X$ 删掉 $W-W^o$，其余维至少 $p+2$。带支撑的局部结果在泛点恰是 $f[Z]_{\rm loc}$。由泛点单射，全局读数等于该推拉的普通类。又 $H^1(B,\Omega_B^1)$ 仅由 $H_j$ 张成，故所有读数都落在
$$
    \boxed{\quad\mathbb C\,c_1(H)^p+
                   \sum_{i=1}^r\mathbb C[i_*D_i].\quad}             \tag{3}
$$

具体记 $e(f)$ 为上述推拉后的类，$H_W=c_1(H)[W]$。由 XXIX (2) 知
$$
             e(1)=M(r+1)N H_W,\qquad
             e(z_i)=L\big([i_*D_i]-rN H_W\big).                   \tag{4}
$$
右端 $M=r!d^r$，$L=(r-1)!d^{r-1}$。因 $H_W$ 是 $c_1(H)^p$ 的非零倍数，这些类已张成 (3)。实际支撑层在下一页单独构造。
