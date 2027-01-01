# 把幂零截面的迹提升为公共零概形上的一份 Ext 类

**手证，待复核。** 本篇至第 47 份给出一个不需要部分次数估计和曲面解消的证明，目的在于把全部正余维的实际延拓界乘上厚度 $m$。

取光滑连通复射影 $X\subset\mathbb P^N$，$\dim X=n\ge3$，$L=\mathcal O_X(1)$，$B=(f=0)\in|L^d|$ 光滑，$m\ge2$。给光滑不可约 $Z\subset B$，$\dim Z=k$，$1\le k\le n-2$，$q=n-k-1$。给定[第 42 份](./42-thick-koszul.zh.md)意义的横向加厚 $Z_m\subset mB$，较低各层记 $Z_j=Z_m\cap jB$。写
$$
 H=(m-1)B,\quad i:H\hookrightarrow X,\quad
 P=\mathcal O_{Z_{m-1}},\quad A=\Omega_X^q.
$$
同名丛在不同底上用下标标记。

## 1　保留取迹前的源

如第 30、42 份，对 $mB$ 上的完美代数 $\mathcal O_{Z_m}$ 取 Atiyah 类的第 $q$ 次幂及楔积，在 $H$ 上取系数，得到
$$
                u:P\longrightarrow P\otimes A_H[q].
$$
这是因为 $P$ 是上述完美代数的导出限制，横向正则列使之无多余 Tor。并且 $\Omega^1_{mB}|_H=\Omega_X^1|_H$。

令 $\mu:P\otimes^{\mathbf L} P\to P$ 为乘法。在 $P$ 的第一槽取带系数迹，
$$
 \Theta_m\in \operatorname{Hom}_H(P,A_H[q]),\qquad
 \Theta_m=\frac{1}{q!}\operatorname{Tr}_1(u\circ\mu).
$$
明确地，源为第二个 $P$，先添 $P^\vee\otimes P$ 的余评价，再对后两个 $P$ 作乘法、施加 $u$，最后对 $P^\vee\otimes P$ 评价，始终使用导出张量积。统一选使普通 Chern 特征为正的 Atiyah 符号约定。

前接单位 $\mathcal O_H\to P$ 即得普通第 $q$ 项读数。再限制至 $B$ 并把 $A|_B$ 投到 $\Omega_B^q$，得到
$$
                     \operatorname{ch}_q(\mathcal O_Z)=[Z]\ne0 .
$$
其非零由与 $L^k$ 的正交数得出。这里用的只有第 30 份逐项主部列与超迹的比较，导出乘法、评价及余评价也随限制函子相容。

尤其在 $Z$ 的一般点 $\eta$ 处，
$$
 \operatorname{Ann}_{\mathcal O_{H,\eta}}(\Theta_{m,\eta})
       = I_{Z_{m-1}/H,\eta}.                     \tag{1}
$$
事实上 $P$ 在 $H$ 上由长 $q$ 的正则列切出，故 $\mathcal E xt^q_H(P,A_H)$ 在 $Z_{m-1}$ 上局部自由，低次 Ext 全零。全局类即该层的一份截面。模 $f$ 后按同一正则列计算 Ext，所得截面在整簇 $Z$ 上不为零，否则前接单位的读数也为零。故在 $\eta$ 模 $f$ 不为零，至少一个坐标在局部 Artin 环 $\mathcal O_{Z_{m-1},\eta}$ 中为单位，证明 (1)。

## 2　公共零概形不必纯维，也不必完全交

给若干 $a$ 次方程，公共零概形 $U\subset X$ 满足
$$
       Z_m\subset U,\qquad \dim U\le k+1,\qquad
                 (m-1)d-(q+1)a\ge C_{X,L}.             \tag{2}
$$
只要求次数上的正整数 $C_{X,L}$ 充分大。令 $\rho:Li^*\mathcal O_U\to P$ 为自然箭头，即先投普通限制再取商。

**提升引理。** 存在唯一
$$
 \theta\in \operatorname{Ext}^q_X(\mathcal O_U,A),\qquad
       Li^*\theta=\Theta_m\circ\rho .
                                                        \tag{3}
$$
尤其不按方程总数收取次数代价。

取全部方程的 Koszul 复形 $K$，第零项为 $\mathcal O_X$。先看
$$
 \operatorname{Hom}_X(K,A[q])
      \longrightarrow \operatorname{Hom}_H(Li^*K,A_H[q]).
$$
这是同构。限制三角中要消去的核是 $K^\vee\otimes A(-H)$ 的第 $q,q+1$ 次超上同调。在复形第 $j$ 项出现 $A(ja-(m-1)d)$ 的直和，只有 $0\le j\le q+1$ 会影响这两个总次数。由 (2) 和 Serre 对偶，所有相关项的层上同调在 $n$ 以下消失，且 $q+1<n$。因此无需就全部扭转统一消失。

其次令 $K^-=\tau_{<0}K$，则有三角
$$
              K^-\to K\to\mathcal O_U\to K^-[1].
$$
在 Cohen–Macaulay 底上，若有界复形 $C$ 集中于上同调次数 $\le-b$，各上同调层支撑余维至少 $c$，丛 $G$ 局部自由，则
$$
          \operatorname{Hom}(C,G[t])=0\qquad(t<b+c).
                                                        \tag{4}
$$
这是逐层的深度消失和局部到整体谱序列，见 [Stacks 0AVY](https://stacks.math.columbia.edu/tag/0AVY)。当 $t=b+c$ 时只剩次序 $-b$ 的层的 $\mathcal E xt^c$ 的全局截面。

对 $X$ 上的 $K^-$ 用 $b=1,c=q$，因为 Koszul 复形在 $U$ 外正合。故
$$
 \operatorname{Hom}_X(\mathcal O_U,A[q])
       \xrightarrow{\sim}\operatorname{Hom}_X(K,A[q]).
$$
对 $H$ 上的 $Li^*K^-[1]$ 则取 $b=2,c=q-1$。这里允许一个完整的 $k+1$ 维分量已经在 $B$ 内，$H$ 仍为 Cohen–Macaulay。得单射
$$
 \operatorname{Hom}_H(Li^*\mathcal O_U,A_H[q])
       \hookrightarrow\operatorname{Hom}_H(Li^*K,A_H[q]).
$$
整个方块自然交换。从右下角提升 $\Theta_m\circ\rho$ 与 Koszul 增广的复合，借上边同构转到左上，再由下边单射得到 (3)。

## 3　对 (3) 的两项核对

由 (4)，$\theta$ 是 $\mathcal E xt_X^q(\mathcal O_U,A)$ 的全局截面。如果一份局部函数 $w$ 在 $U$ 的每个最大维数 $k+1$ 分量的一般点**连同概形重数**杀掉 $\mathcal O_U$，则 $w\theta=0$。因为乘法经 $w\mathcal O_U$ 分解，该像层的支撑余维至少 $q+1$。此论证也说明 $\mathcal E xt_X^q$ 的截面由这些一般点决定。后一断言可在仿射开部取一个只在较低维集合消失的函数 $w$，使该截面被 $w$ 杀掉。乘 $w$ 后 $\mathcal O_U$ 的核和余核在最大分量上都为零，故 $\mathcal E xt_X^q$ 上乘 $w$ 单射，由两次短正合列及深度消失即见。

若 $\mathcal O_U$ 满射到同一支撑、在所有 $k+1$ 维分量一般点同构的 $\mathcal O_{U'}$，则
$$
          \operatorname{Ext}^q_X(\mathcal O_{U'},A)
                 \xrightarrow{\sim}\operatorname{Ext}^q_X(\mathcal O_U,A).
$$
对核用余维 $q+1$ 的消失即可。实际只需一般点同构，允许支撑另差低维部分。
