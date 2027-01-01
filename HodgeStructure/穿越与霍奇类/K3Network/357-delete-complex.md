# 丢掉插入项时的普通上同调复形只留零次

这里解决 [348](./348-root-double.md) 遇到重复字母时出现的额外移位。后两份会把它们从**同一次二次换底的真实族**中去掉，不必按 356 的所有过滤层作逐层换底。本页只看一次箭头在普通上同调层上的作用。没有用 K3 上任何形式性定理。

## 一　保留箭头的移位

在 $X=S\times A$ 上给一对 $(F,d)$，$F$ 是有界导出对象，$d:F\to F[1]$ 且 $d[1]d=0$。定义一份真正的层复形 $J(F,d)$，第 $q$ 项为 $\mathcal H^q F$，微分为 $d$ 所诱导的箭头。它不是只记这些项的直和。仍用 351 的字母，写
$$
       R_i F=Rp_{A*}\mathbf R\mathcal Hom(p_S^*Q_i,F),\qquad
       P_i F=Q_i\boxtimes R_i F,\qquad
              C_i^\sharp(F,d)=J(R_i F,R_i d)[1] .
$$
先不作移位的 $R_i$ 在以下公式中按后复合使用。取
$$
   F'=F\oplus P_i(F)[1],\qquad
        d'=\begin{pmatrix}
          d&\varepsilon_F[1]\\0&-P_i(d)[1]
             \end{pmatrix},                                       \tag{1}
$$
$\varepsilon_F$ 是求值。这是 345 (2) 中只保留删除分量的形式。原平方为零时，(1) 仍平方为零，由求值自然性可知。

把 $J$ 作用在 (1) 上得到
$$
     J(F,d)\longrightarrow J(F',d')
       \longrightarrow Q_i\boxtimes C_i^\sharp(F,d)
                                     \longrightarrow J(F,d)[1].    \tag{2}
$$
这是实际复形的锥三角，因为取普通上同调层时，(1) 的底对象**事先就是直和**，两份对角给旧复形及其移位，异项正是求值。没有对普通的非分裂三角施用不正合的逐度上同调函子。

## 二　带一份额外测试时的三角

记 $X_j=J(R_jF,R_jd)$。施 (1) 后有实际复形的锥
$$
       X'_j=\operatorname{Cone}
         \left(X_i\otimes\operatorname{Ext}^\bullet(Q_j,Q_i)
                                 \xrightarrow{\rm comp} X_j\right). \tag{3}
$$
这里有限维分次向量空间取零微分；各处公式均在规范的直和识别下。因为
$$
       R_jP_i F\simeq R_iF\otimes
                             \mathbf R\operatorname{Hom}(Q_j,Q_i)
$$
按所示顺序放各位置，取普通上同调层即是 Künneth 直和；$R_jP_i d$ 只在第一项作用。经求值的映射正是将右边的单槽扩张向前预合。因此在 $X_j$ 上始终有对各个 $\operatorname{Ext}^\bullet(Q_k,Q_j)$ 的右复合作用，满足结合律。例如先后向右张一份 $f$ 和 $g$，从 $R_iF$ 和两份普通复 Hom 作 Künneth 后，两条箭头正是 $((x f)g)$ 与 $x(f g)$。全程不用把一次箭头从 $x$ 的右边搬到左边。普通上同调的分解只是对单独的每一张求值作一次计算，不假定全部导出 Hom 范畴已经同构于其上同调代数。

于是 $C_j^\sharp=X_j[1]$ 逐步具有与 351 (2) 完全相同的三角。对 $j=i$，(3) 中从第一份 $X_i$ 的求值为恒等，故投到 $e_i$ 对应的第二份有 $C_i^{\sharp\prime}\simeq C_i^\sharp[-1]$。对 $j\ne i$，中间张的向量空间只有一次，得
$$
      C_j^\sharp\longrightarrow C_j^{\sharp\prime}
       \longrightarrow C_i^\sharp\otimes V_{ji}\longrightarrow C_j^\sharp[1] .
$$
投向所添直和项的箭头与上述右复合作用相容。所有移位使用锥的负微分约定，若改将 $V_{ji}$ 排在首位，换序的 Koszul 号不影响以下满射性。

## 三　消掉全部移位

从 $(\mathcal O_Z,0)$ 开始，照 351 的字母词反复作 (1)，得到 $(F^\oplus,d_-)$。则
$$
                    H^q\big(J(F^\oplus,d_-)\big)=0
                                      \qquad(q\ne0).                 \tag{4}
$$
证明只须将 351 的归纳应用到 (2)(3)。初始每个 $C_i^\sharp=L_i$。刚碰到的字母只留下对应层移位 $[-1]$，仍未碰到或不是最后字母的各项都为普通层。具体地，紧邻的两步依次用 $i,j$ 时，后一份 $C_j^\sharp$ 到上步新增的 $C_i^\sharp\otimes V_{ji}$ 满射，因为两步以前的 $C_j^\sharp$ 为普通层。用 (3) 的右作用再张 $V_{ij}$，随后投到 $\operatorname{Ext}^2(Q_i,Q_i)$，得到普通层上的满射，因 $V_{ji}\otimes V_{ij}$ 的 Serre 配对满。这正是消掉前一枚移位所需的连接，由投向新增项与预复合的相容性。其核仍是普通层。于是每步 (2) 的第三项都是普通层，第一项归纳为普通层，中项也只留零次，证毕。

这里的 (4) 不在说 $F^\oplus$ 本身只有零次。它可以有许多移位。用 (4) 时必须记住普通上同调层上的**另一张微分** $d_-$。
