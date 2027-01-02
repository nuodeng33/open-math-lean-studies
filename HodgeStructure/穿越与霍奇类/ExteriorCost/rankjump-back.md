# 从仿射开部本身逆向取回。只要奇维不低于输入维数

沿 [414](./rankjump-classes.md)，$d\le k<n$ 且 $k$ 奇数。令 $Z$ 为预先固定的光滑复射影簇。在同一组非常一般的选择上，对任意 $b\ge1$，
$$
   \mathrm{HC}(Z\times S^b)
      \quad\Longleftrightarrow\quad\mathrm{HC}(Z\times F^b)
      \quad\Longleftrightarrow\quad\mathrm{HC}(Z\times(Y')^b).
\tag{1}
$$
各项指全部余维的通常有理霍奇猜想，开部逐次取最低权。特别一张 $d$ 维原簇可由一张**维数恰为 $d$ 或 $d+1$** 的光滑仿射簇作此检验，后者是同维仿射空间一张超面补上的全对称有限平展盖。这里不将等价归约当作一般猜想已证。

## 一　到原簇的实际箭头

入口 $f':Y'\to S$ 来自光滑射影截面上的 $\bar f:F\to S$。取
$$
          L:H^i(F)\longrightarrow H^i(S),\qquad
                          L(\alpha)=\bar f_*(\xi^{k-d}\alpha).
$$
这是同次实际代数对应，满足 $L\bar f^*=e$，其中 $e>0$ 是整数。

事实上由 $[F]=\xi^{n-k}$、$K+E=V$ 和射影丛公式，对任意 $\beta\in H^*(S)$，
$$
       L\big(\bar f^*\beta\ z^i\xi^j\big)
             =\beta\ \operatorname{pr}_{S*}
                           \big(z^i c_{d+j}(E)\big),\qquad i,j\ge0 ,
\tag{2}
$$
其中 $\operatorname{pr}_S:X=S\times\mathbf P^d\to S$。取 $i=j=0$，得到
$$
              e=\int_{\{s_0\}\times\mathbf P^d}c_d(E)
                       =\binom{2d}d a^d+O(a^{d-1})>0.
$$
取 $i+j>0$ 时，(2) 右端为 $\beta$ 乘一枚原簇上正余维的实际代数类。

记 $I\subset H^*(S)$ 为 $h,c_i(T_S)$ 的正次理想，即由 $h$ 和 $i>0$ 的陈类生成的理想。式 (2) 的正余维系数均在 $I$ 中，因为 $T_X$ 为两因子切丛的直和。另有 $H^u(S)\subset I$ 对每个 $u>d$ 成立，由硬 Lefschetz 即得。

## 二　开限制核在此箭头下只产生低档误差

写 $j_F:Y'\hookrightarrow F$。则
$$
                       L(\ker j_F^*)\subset I .
\tag{3}
$$
先核对 $f'^*$ 在 $i\le k$ 时为单射。由 411 只需从 $Y$ 限到 $Y'$ 的单射。在 $U$ 上用有限平展盖的直像局部系统平移 $[n]$，是反常层。按 [de Cataldo–Migliorini，Theorem 5.1.2](https://arxiv.org/pdf/0805.4634#page=11) 的强弱 Lefschetz 定理，对一般超面的相对普通上同调在次数小于 $n$ 时为零。所用 $U\hookrightarrow\mathbf P^n$ 是仿射嵌入。平展有限换底后即给 $Y$ 的相对消失。逐次取一般旗，得 $H^i(Y)\to H^i(Y')$ 在 $i<k$ 时同构，$i=k$ 时单射。

对 $O$ 中的输入先写成 (2) 那样的和。因为在 $Y$ 上已有 $\xi=0,\ z=-h$，若限制为零，所有常数项之和必在 $I$ 中。确实 $i\le k$ 时用上段单射，较高次自动成立。式 (2) 给出所需包含。

对中间次数的 $W$，先注意 $L(W)=0$。因为在 $G$ 中的 Gysin 等于零，直接与 $H^k(G)$ 的限制配对即知。还须保证若 $O^k$ 与 $W$ 的和在开部限制为零，则 $O^k$ 那份本身也如此。在动超面参数上再缩一个非空开部，开限制成为局部系统之间的同态，由可构造性即得。$O^k$ 逐点不动，$W$ 非零时是无不变量的单模，缩开部不减单值群。两份限制像交零，故 (3) 成立。

## 三　附乘及向低次归纳

假定 $Z\times(Y')^b$ 的有理霍奇类都有代数来源。对 $Z\times S^b$ 上一枚余维 $p$ 的有理霍奇类 $\alpha$，把它拉到 $Z\times(Y')^b$，选一份代数代表，再闭包到 $Z\times F^b$，所得类记为 $\widetilde\alpha$。两种提升之差
$$
                   \widetilde\alpha-(1\times\bar f^b)^*\alpha
$$
在开部为零。按有理 Künneth，此核是至少有一个 $F$ 位置在 $\ker j_F^*$ 的各项之和。

经 $1\otimes L^{\otimes b}$ 后得
$$
            (1\otimes L^{\otimes b})\widetilde\alpha -e^b\alpha
                \in \sum_{\nu=1}^b I_\nu H^*(Z\times S^b) .
\tag{4}
$$
左端整体为有理霍奇类，第一项已代数。右端取相同次数后是从低次按上述代数生成元乘法再求和的像。补 Tate 移位后由纯可极化霍奇结构半单性可取有理霍奇原像。于是按 $p$ 递增，右端所需类都可用已实现的低次类乘正次陈类或超面类得到。再除以 $e^b$ 即给 $\alpha$。这里不用假设 $\widetilde\alpha$ 的 Künneth 分量分别都代数。结合 414 即证 (1)。

反向这一证明实际上对任一 $d\le k<n$ 有效，包括 $k$ 偶。此时将第二节末段 $W$ 的单性改为纯可极化变分的单值半单性即可，因为 413 的全局不变圈和正交分拆不依赖奇偶，$W$ 无平凡子商。未据此断言偶维全部幂的正向成立。
