# 有公共零点时，多出的一项是一个精确商群

记号沿 [491](./491-contact-zero.md)。令
$$
 K_s=\ker\left\{\mathrm{CH}_s(F)
         \xrightarrow{(i'_*,p'_*)}
                   \mathrm{CH}_s(\Delta')\oplus\mathrm{CH}_s(Z)\right\}.
$$
取任一族别的 $\lambda_+$。在 $\mathrm{CH}_{k-2r}(Z)$ 中置
$$
                   J_k=p'_*\big(d^*\lambda_+\cap K_{k-r}\big).
$$
**整结果。** 有正合列
$$
 \begin{split}
  0\to \mathrm{CH}_{k-2r}(Z)/J_k
       \xrightarrow{\ u\mapsto[u\times Q]\ }
              \mathrm{CH}_k(D)
       \longrightarrow
     \left(\bigoplus_{j=0}^{2r-1}\mathrm{CH}_{k-j}(X)\right)
                       \oplus \mathrm{CH}_{k-r}(\Delta)
                      \to 0 .                                         \tag{1}
 \end{split}
$$
只断言短正合，未假设它整分裂。左侧箭头将外积项推入 $D$。所有数据可置换为同时乘任意固定射影概形后的数据，故保留相对测试。若 $Z$ 为空，则正合列给回 W1764–66。

## 一　计算 $\theta$ 在整格的剩余

在 $Q\times Q$ 中，取
$$
 N=\{(x,y):B(x,y)=0\},\qquad U=(Q\times Q)\setminus N .
$$
$U$ 的两个投影都是 Zariski 局部平凡的仿射空间丛。具体在第一枚位置为各向同性线取一份非零标架 $x$，在开邻域取双曲补向量 $x'$，令 $B(x,x')=1$。
在 $B(x,y)=1$ 的标架下，$y=x'+w-q(w)x/2$，其中 $w$ 在该双曲平面的正交补内。因而两份
$\mathrm{CH}^r(Q)\to\mathrm{CH}^r(U)$ 均为同构。也可只用 Zariski 局部平凡与 Chow 局部化得满性，再由复流形上纤维可缩使 Betti 拉回同构及 $Q$ 的整循环类单射得单性。满性可逐个底子簇的泛点按仿射空间的 Chow 群消去，再对像维数归纳。

$B(x,y)$ 在 $U$ 上给 $h_y=-h_x$。故模掉一次 $h_x^r$ 的整倍数后，剩余中次恰为 $\mathbf Z$，$x$ 或 $y$ 上任一族的极大平面类都给单位。

令 $C$ 为 491 第三节的通用旗标所给 $T[Q]$ 在 $Q\times Q$ 的类。它支撑在 $N$，余维 $r$。按两因子的整胞腔基，写为
$$
       C=\operatorname{pr}_y^*\lambda_{\sigma}
          +\sum_{j=1}^{r-1} n_j h_x^j h_y^{r-j}
          +\operatorname{pr}_x^*\theta .
$$
第一项由在 $x$ 的一般纤维上取到所选族极大平面给出，最后一项即乘 $[\mathrm{pt}]_y$ 后沿第一投影推回。限制到 $U$ 时整体为零，故
$$
                        \theta\equiv\pm\lambda_+
                                      \pmod{\mathbf Z h^r}.          \tag{2}
$$

## 二　投影到最后一行以外

把 491 第一节第一行的中间群按该页所列坐标分开，先模掉 $Z\times Q$ 的最后一行 $A_{2r}$。从左到中的第一支已是各 $i_*u_j,i'_*t$。下面验证 (1) 的右侧确实为这张去掉末行的表的余核。

设 $\ell_Z=c_1(L|_Z)$，$b\ge1$。对 $E$ 上的任一类 $w$ 有
$$
 \begin{aligned}
 p_*\big((\ell')^b\cap w\big)
  &=\ell_Z^b\cap p_* w
    -p_*\left(
         \sum_{s=0}^{b-1}
                (\ell')^{b-1-s} (p^*\ell_Z)^s
                        \cap i^! i_*w\right).                    \tag{3}
 \end{aligned}
$$
确实 $p^*\ell_Z-\ell'=c_1(\mathcal O(E)|_E)$，用 Cartier 自交公式及幂的差分。对 $t$ 先推至 $E$，同式适用；右端的 $i_*w$ 只需 $i'_*t$，因其由后者向 $X'$ 推得。没有要求 $F$ 在 $\Delta'$ 内是 Cartier。

依 (3)，491 式 (1)、(2) 的第二支中，凡依赖 $i_*u_j,i'_*t$ 的部分都可用中间群的第一支从第二支减去。这些整行变换可逆。余下的第二支只要将各次 $\ell'$ 全换为 $\ell_Z$ 的同次幂，在 $p_*u_j,p'_*t$ 上作用。按 $A_0,\ldots,A_{r-1},R,A_r,\ldots,A_{2r-1}$ 的顺序，正是一份下三角阵，对角全一，另计整支的公共负号。
取三角逆后，去掉最后一行的表成为 491 第一节第二、三行的各自直和，余核恰为 (1) 的右端群。

## 三　最后一行何时给零

一枚 $u\times[Q]$ 推到 $D$ 后给零，当且仅当其在 $Z\times Q$ 的坐标作为纯粹末项，是第一节那张完整表的一条关系。上节的行变换只作用在余下坐标，故给出这种关系的条件恰是
$$
                 i_*u_j=p_*u_j=0\quad(\text{各 }j),\qquad
                             t\in K_{k-r}.
$$
491 式 (1) 在末行的贡献此时为零，由 (3) 即知。式 (2) 的贡献为 $p'_*(d^*\theta\cap t)$，至多差公共号。由 (2)、(3)，它与 $p'_*(d^*\lambda_+\cap t)$ 只差统一号。反之给任一 $t\in K_{k-r}$，取全部 $u_j=0$ 就能得到相应关系。因此核恰为 $J_k$。这证明 (1)，也说明交换两族不改变 $J_k$。

特别 $J_k$ 中每个元素向 $X$ 的推前都为零，因为 $d^*\lambda_+$ 在整个 $\Delta'$ 上有定义，故可先沿 $i'$ 推前。不能只从推到 $X$ 为零就反向判定。下面给出在光滑射影底上 $J_k$ 确实非零的实例。
