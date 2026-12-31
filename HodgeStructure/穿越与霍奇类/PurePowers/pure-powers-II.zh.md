# 同时消去全部标量项的有理选择

接[第一份](./pure-powers-I.zh.md)。固定 $r,\ h_i\ge n+1$ 及 $1\le p_i\le n$。令
$$
 T_i=[w^h](w_i-x_i)^{p_i}
            \left(b_0+\sum_{j=1}^r b_j w_j\right)
               \prod_{j=1}^r(1+\ell_j(w))^{h_j-\mathbf1_{j=r}} .
$$
需要 $T_i=0$ 对每个 $i$ 成立。因齐次性，换回 $qL$ 就是前页 (5)。同时要求前页的各个 $M^{(p)}$ 可逆。

## 1 先在稀疏点取实根

取
$$
 \ell_i=w_i+\epsilon w_r\ (i<r),\qquad \ell_r=w_r,\qquad
           b_0=b_r=1,\quad b_j=0\ (0<j<r).
$$
暂时把 $b_0,\ldots,b_{r-1}$ 都视为可变参数，在这一组数值处做行列式检验。$\epsilon=0$ 时 $M^{(p)}$ 是单位矩阵，$T_i$ 为
$$
          P_{p_i,h_i}(x_i)=\sum_{j=0}^{p_i}
                \binom{p_i}j\binom{h_i}j(-x_i)^{p_i-j}.
$$
$P_{p,h}$ 有 $p$ 个不同的正根。确实用
$$
 \frac1{p!}\frac{d^p}{dt^p}\big[t^h(t-1)^p\big]
          =t^{h-p}\sum_{j=0}^p\binom pj\binom hj t^{p-j}(t-1)^j ,
$$
由 Rolle 定理逐次求导，最后在 $(0,1)$ 有 $p$ 枚不同的根，换 $x=t/(1-t)$ 即可。每个 $i$ 取其中任一枚单根 $\xi_i$，则小 $\epsilon$ 时 $T_i$ 有相应的实单根 $x_i(\epsilon)$。各行的未知 $x_i$ 互相独立。

## 2 为什么一枚额外线丛有足够的自由度

考察矩阵
$$
        J_{ij}=\partial T_i/\partial b_j,\quad
                       1\le i\le r,\quad 0\le j<r
$$
于上述实单根。偏导取时固定 $x_i$。记
$$
   A_i=[w^{h_i}](w-\xi_i)^{p_i}(1+w)^{h_i-1},\quad
   B_i=[w^{h_i-1}](w-\xi_i)^{p_i}(1+w)^{h_i-1}.
$$
于是 $A_i+B_i=P_{p_i,h_i}(\xi_i)=0$，且 $A_i\ne0$。后一句也可直接由
$$
             A_i=\left.\frac{p_i P_{p_i,h_i}(x)
                                -x P_{p_i,h_i}'(x)}{h_i}\right|_{x=\xi_i}
$$
看出。

第 $r$ 行在 $\epsilon=0$ 等于
$$
                       A_r(1,h_1,\ldots,h_{r-1}).
$$
其余每行在 $\epsilon=0$ 全零，不论 $x_i$ 为何，因为第 $r$ 个位置还少一次 $w_r$。所以对该行取一阶项时不会出现 $x_i'(\epsilon)$。若 $i<r$，恰取一次 $\epsilon w_r$ 得
$$
 \begin{aligned}
 \lim_{\epsilon\to0}J_{i0}/\epsilon&=h_i A_i,\\
 \lim_{\epsilon\to0}J_{ij}/\epsilon&=h_i h_j A_i\quad(0<j<r,\ j\ne i),\\
 \lim_{\epsilon\to0}J_{ii}/\epsilon&=h_i B_i .
 \end{aligned}
$$
第一式取自第 $i$ 块，取自别的块会使该块本身次数不足。第二式还有可能由 $j$ 块补送一次，但那一项带 $P_{p_i,h_i}(\xi_i)=0$。第三式只能来自第 $i$ 块。

把前 $r-1$ 行各除以 $\epsilon$ 后取极限，逐行减去末行的相应倍数，余下对角项为
$$
                h_i(B_i-h_i A_i)=-h_i(1+h_i)A_i\ne0 .
$$
所以充分小的正 $\epsilon$ 处矩阵 $J$ 可逆，且所有 $M^{(p)}$ 均可逆。$r=1$ 时没有除以 $\epsilon$ 的行，直接用 $A_1\ne0$ 即可。

## 3 精确有理化

把 $\ell_i$ 中原为零的系数改成足够小的正实数，也把 $b_1,\ldots,b_{r-1}$ 改成足够小的正实数。每一行的单根随之连续延拓，$J$ 和所有 $M^{(p)}$ 仍可逆。现在固定 $b_r=1$，把 $\ell_i$ 及 $x_i$ 都在此点附近改成有理数。以 $b_0,\ldots,b_{r-1}$ 为未知量，行方程 $T_i=0$ 是有理线性系统，系数矩阵恰为 $J$。解唯一且有理。由连续性，解仍严格正，所有相关行列式仍非零。

因此实数扰动只为证明存在一个非空开区。最后真正选取的参数均为有理数，消去为精确等式。若要搜索，只需枚举有理 $\ell_i,x_i$，逐组解线性表并检验正性和各行列式。无需数值近似的验收标准。
