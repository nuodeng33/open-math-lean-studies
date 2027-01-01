# 单子中逐点挑选子式，给出与秩无关的平方根界

沿用主册 1309、1313 的光滑二次超曲面旗。设 $D$ 维数至少三，$T$ 为其中光滑线性三维截面，$C\subset U\subset T$ 依次为光滑线性二次曲线、二次曲面。设 $F$ 是 $D$ 上任意正秩的丛，在 $T$ 上的有理陈特征等于秩 $r$。写
$$
        F|_C=\bigoplus_i\mathcal O_{\mathbb P^1}(b_i),
          \qquad L=\sum_i\lfloor b_i^2/4\rfloor .
$$
可在特征零代数闭域上计算。维数、秩及分裂次数 $0,1,-1$ 的出现次数都不计入下面的常数。

**手证。** 有
$$
                H^q(D,\operatorname{End}F(-j))=0
                       \qquad (q=0,1,2,\ j\ge26L+6).                 \tag{1}
$$
这里把主册 1313 中的二次式降成 $L$ 的一次式。若 $F$ 是 $mD_K$ 上实际丛的约化且主册 1307 的域读数非零，则
$$
           m<26L+6\le13\,b(F)^2+6,\qquad b(F)=\sum_i (b_i)_+.        \tag{2}
$$
主册 1311 的乘积情形若读数非有理代数，则同一不等式对某个 $x$ 的 $b_x(F)$ 成立。可以逐层重选秩。与[任意奇数 $a$ 的固定秩构造](./quadric-cumulants.md)合起来，泛点版非零读数在允许任意秩时的最小代价恰为平方根阶。上界中的固定秩未必等于主册指定的 $2a$。本页并未给有理霍奇输入取低值的普遍理由。

## 一　从一条固定直线得到经过任意点的可控直线

先在 $\mathbb P^3$ 上取一份秩 $2r$ 的丛 $V$，满足
$$
           \mathrm{ch}(V)=r(1+e^{-h}),\qquad
           V|_{\ell_0}=\bigoplus_{i=1}^{2r}\mathcal O(g_i)
$$
其中 $h$ 为超平面类，$\ell_0$ 只是一条**预先指定**的直线。按 $g_i$ 降序排列，记
$$
              \delta(g)=\tfrac12\sum_i g_i(g_i+1)
                        =\tfrac12\left(\sum_i g_i^2-r\right).
$$
对每个闭点 $x$，存在过 $x$ 的直线 $\ell$，其分裂次数 $d_i$ 满足
$$
                     \delta(d)\le4\delta(g).                         \tag{3}
$$

若 $x\in\ell_0$ 取原线。否则取 $x$ 和 $\ell_0$ 张成的平面，在 $x$ 吹起，得 $\Sigma$，以 $H,P$ 表平面线的拉回及例外曲线。过 $x$ 的铅笔给 $\Sigma\to\mathbb P^1$，纤维类 $H-P$。把 $V$ 拉至 $\Sigma$，按铅笔的泛纤维分裂次数 $d_1\ge\cdots\ge d_{2r}$ 取逐一加一枚线的过滤。用一般纤维即可得到同一组次数。具体可在函数域的射影直线用分裂定理，分裂同构和逆同构均在缩小底后有定义。

将过滤各步在全曲面上取饱和延拓，即在泛点指定向量子空间后与丛取交。所得子层相干，商无挠，故子层在光滑曲面上局部自由。逐项商是无挠秩一层，记一陈为
$$
                        u_i H+(d_i-u_i)P.
$$
这是因为与 $H-P$ 的交数为 $d_i$。各步子层限制到 $\ell_0$ 的严格变换仍给层单射，因饱和商没有被该曲线方程杀掉的元。因此取行列式得
$$
          \sum_{i\le j}u_i\le\sum_{i\le j}g_i,\qquad
                 \text{全和相等}.
$$
乘递减的 $d_i$ 并作分部求和，得到 $\sum_i u_i d_i\le\sum_i g_i d_i$。逐项商与其双对偶只差零维余商，故
$$
         r=2\int_\Sigma\mathrm{ch}_2(V)
            \le\sum_i \big[u_i^2-(d_i-u_i)^2\big]
            \le\sum_i (2g_i d_i-d_i^2).
$$
从而
$$
          \sum_i(d_i-g_i)^2\le2\delta(g).                            \tag{4}
$$
特别地，这一估计不需任何直线上的半稳定性。

写 $e_i=d_i-g_i$。整数性给 $(e_i-g_i)(e_i-g_i-1)\ge0$。因此
$$
 \begin{aligned}
   d_i(d_i+1)&\le2g_i(g_i+1)+2e_i^2,\\
   \delta(d)&\le2\delta(g)+\sum e_i^2\le4\delta(g).
 \end{aligned}
$$
这就是 (3)。

## 二　小次数的满秩子式没有公共零点

取 $\mathbb P^3$ 上一份 Horrocks 单子
$$
             A\to B\xrightarrow{\beta} G,\qquad
             V=\ker\beta/A .
$$
这里 $A,B,G$ 都是线丛直和，$\beta$ 满射，左箭头是子丛包含。参见[任意秩情形的 Horrocks 单子](https://arxiv.org/pdf/2111.13086#page=3)。也可直接用 $H^1_*V$ 的有限个生成元构造 $0\to V\to V'\to G\to0$ 使 $H^1_*V'=0$，再对 $V'^\vee$ 同样构造扩张并对偶，所得中间项 $B$ 的一、二次中间上同调全消失，按 Horrocks 分裂准则就是线丛直和。由这两条短正合列
$$
                M=H^1_*V=\operatorname{coker}H^0_*(\beta).
$$
$G=0$ 时 $M=0$。以下设 $G$ 正秩。写 $B=\bigoplus\mathcal O(-p_i)$，$G=\bigoplus\mathcal O(-q_i)$，指标范围各取其秩。

对过 $x$ 的上节直线 $\ell$，令
$$
         D(t)=h^0(G_\ell(t))+h^0(A_\ell(t))
                         +h^0(V_\ell(t))-h^0(B_\ell(t)).
$$
因 $h^0((\ker\beta)_\ell(t))\le h^0(A_\ell(t))+h^0(V_\ell(t))$，有
$$
                 D(t)\ge\dim\operatorname{coker}H^0(\beta_\ell(t)).
$$
它两端有限，且
$$
                         \sum_{t\in\mathbb Z}D(t)=\delta(d).          \tag{5}
$$
确实一条次数 $z$ 的线从负无穷求和到大 $T$ 给 $\binom{T+z+2}2$。秩、一次项因 $[B]=[A]+[V]+[G]$ 抵消，剩余平方项中来自 $V_\ell$ 的是 $\sum d_i^2/2$，另三部分合为 $-\int_{\mathbb P^3} h\,\mathrm{ch}_2(V)=-r/2$。

将 $\beta(x)$ 的各列按 $p_i$ 递增排列，从前到后每遇独立的一列就选入。记选出的下标集为 $I$，各 $p_i\le t$ 的列在该点共同张成的维数为 $u(t)$。贪心选取保证
$$
                 u(t)=\#\{i\in I:p_i\le t\}.
$$
$G_\ell(t)$ 的截面在 $x$ 张成的维数是 $v(t)=\#\{i:q_i\le t\}$，而 $B_\ell(t)$ 的截面经过 $\beta$ 在该点张成的维数是 $u(t)$。故有
$$
            0\le v(t)-u(t)\le
              \dim\operatorname{coker}H^0(\beta_\ell(t))\le D(t).
$$
于是这份在 $x$ 非零的最大子式次数为
$$
           \sum_{i\in I}p_i-\sum_i q_i
                =\sum_{t\in\mathbb Z}\big(v(t)-u(t)\big)
                \le\delta(d)\le4\delta(g).                          \tag{6}
$$
这里的列集只在 $x$ 处选定，在全部扭数上同时有效。各点可以选完全不同的列集。

设 $L=\delta(g)$。每份最大子式都消去 $M$，由伴随矩阵恒等式得出。若 $L=0$ 则有非零常数子式，$M=0$。若 $L>0$，把次数至多 $L$ 的子式补到次数 $L$，把次数至多 $4L$ 的子式补到次数 $4L$，分别允许乘任意相应次数的齐次式。第一批没有在 $\ell_0$ 上的公共零点，因为此线上可直接用 (6) 的第一项上界 $\delta(d)=\delta(g)$。其公共零点在 $\mathbb P^3$ 中至多一维，否则会和 $\ell_0$ 相交。第二批没有任何公共射影零点。

于是取第一批的两枚一般线性组合及第二批的两枚一般线性组合即可组成正则列。具体可逐次避开先前交集的各分量，由四元多项式环 Cohen–Macaulay 得正则性。商的 Hilbert 级数为 $(1+z+\cdots+z^{L-1})^2(1+z+\cdots+z^{4L-1})^2$。记 $\mathfrak m$ 为正次理想，则
$$
                         \mathfrak m^{10L-3} M=0.                     \tag{7}
$$

## 三　二次投影和最后的界

现在取 $F|_T$ 或其对偶，记为 $E$。从 $\langle C\rangle$ 内的一个不在 $T$ 上的点作线性投影 $\pi:T\to\mathbb P^3$，这是有限平坦二重覆盖，$\mathcal O_T(1)=\pi^*\mathcal O(1)$，$\pi_*\mathcal O_T=\mathcal O\oplus\mathcal O(-1)$。且 $C,U$ 分别是一条线 $\ell_0$ 和一个面的完整逆像。由 Riemann–Roch，$V=\pi_*E$ 满足第一节陈类条件。对 $E|_C$ 每个分裂次数 $b$，经二投得到两份
$$
             \mathcal O_{\ell_0}(\lfloor b/2\rfloor)
              \oplus \mathcal O_{\ell_0}(\lfloor (b-1)/2\rfloor).
$$
可按任意整数扭下的截面数验算。因此 $\delta(g)=\sum_i\lfloor b_i^2/4\rfloor=L$。

由主册 1313 第一节的曲面估计，$H^1(U,E(t))=0$ 对 $t\ge3L$ 成立。回顾其理由，$a(t)=h^1(U,E(t-2))$ 在 $t=1$ 至多为 $L$，因为 $\chi(E|_U(-1))=0$，零次、二次由向 $C$ 负扭限制求和。$a(t+1)-a(t)$ 至多为 $h^1(C,E(t-1))$，这项从一求和到无穷至多为 $L$。从 $t=L+2$ 起 $E|_C(t-1)$ 零正则且一次消失，故 $a(t)$ 若非零则下一步至少减一，见[三维截面第二节](./fixed-threefold.md)。所以 $a(3L+2)$ 及以后为零。

于是 $M_{t-1}\to M_t$ 乘截面 $U$ 的平面方程在 $t\ge3L$ 满射，故由 (7) 得
$$
                  H^1(T,E(t))=0\qquad(t\ge13L).
$$
$L=0$ 时由第二节已对所有 $t$ 得到。曲线上 $H^0(C,E(-j))=0$ 对 $j\ge L+1$ 成立。由曲面对偶和上述曲面估计，$H^1(U,E(-j))=0$ 对 $j\ge3L+2$ 成立。沿旗从足够负的扭数往回倒推，再用 $K_T=\mathcal O_T(-3)$ 对偶，得到
$$
 H^q(T,E(-j))=0\quad
   \begin{cases}
      q=0,\ j\ge L+1,\\
      q=1,\ j\ge3L+2,\\
      q=2,\ j\ge J:=13L+3 .
   \end{cases}
$$
故 $F|_T$ 为 $(J-2)$ 正则。按主册 1313 第三节，取逐次评价消解，最初三项是 $\mathcal O_T(-J+2-i)$ 的直和，$i=0,1,2$。每次评价的核加一扭即零正则，用的是原评价截面满射与 $\mathcal O_T$ 一正则。对偶再张 $F(-j)$，当 $j\ge2J$ 时三项的零至二次群均为零，故自同态的零至二次群都为零。再向高维逐层由限制列倒推即得 (1)。

最后主册 1309、1311 的实际延拓不再增加这个阈值。若 $m\ge26L+6$，逐层二次障碍消失，实际丛可延至所有厚度后代数化。乘积情形要求对所有 $x$ 成立，再由 Leray 总体消失。由 $\sum b_i=0$，正负两侧各自的平方和均至多 $b(F)^2$，这便给出 (2)。
