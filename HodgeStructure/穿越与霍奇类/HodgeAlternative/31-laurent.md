# 去掉二十二种长度的限制，并算出任意参数的全部余维

取复射影 K3 曲面 S 的创生空间。沿[第十二份](./12-split.md)，把半例外除子杯乘记作 $\partial$，写
$$
 U_j=q_j(1),\quad P_j=q_j(\mathbf p),\quad X_{j,\nu}=q_j(x_\nu),
$$
其中 $x_\nu$ 是扩域后二次交型的正交归一基，$\nu=1,\ldots,22$。记 $X_i X_j=\sum_\nu X_{i,\nu} X_{j,\nu}$。全部字母按下标 j 赋权。以下指数和对数都在按权完备的创生多项式中，杯乘指数 $e^{s\partial}$ 单列。

**全次数公式。** 对任意参数 s 置
$$
 a=s(s+1),\quad b=s+1,\quad L_j=\binom{bj-1}{j-1},\quad
 B_{ij}=-\frac{a L_iL_j}{i+j}.
$$
则对每个 n，
$$
\boxed{
\begin{aligned}
 &\left[e^{s\partial}
        \exp\left(\sum_{j\ge1}\left(\frac{U_j}{j^2}+P_j\right)\right)
                                      \right]_{\mathrm{wt}=n}\\
 &=\left[\exp\left(
        \sum_{j\ge1}\frac{L_j U_j}{j^2}
       +(1-(n-1)a)\sum_{j\ge1}L_j P_j
       +\sum_{i,j\ge1}B_{ij}\left(\frac{X_i X_j}2-\frac ji U_i P_j\right)
                       \right)\right]_{\mathrm{wt}=n}.
\end{aligned}}                                                       \tag{1}
$$
左边的求和号涵盖两个初始项，真空向量省略。一个关键点是右边**依赖最后提取的权 n**，不能去掉两边的权投影。公式系数有理，所有分母先在特征零中处理。

由此在 $(n-1)a=1$ 时，单独的点项全部消失。单位字母使余维比权少一，点字母使余维比权多一，二次字母不改变差值。故高于权 n 的项全部消失，且中次只保留二次指数
$$
        \exp\left(\sum_{i,j\ge1}
               B_{ij}\left(\frac{X_i X_j}2-\frac ji U_i P_j\right)\right).
                                                                    \tag{2}
$$
由创生算子的配对，单槽长度 i 给 $(-1)^{i-1}i$。以点测试 $U_i$、单位测试 $P_j$ 恰给额外系数 $-j/i$，正是 $M(D_i^{-1}\mathbf p,D_j^{-1}1)$。指数展开给所有带标号配对各一次。因此[第十六份式 (1)](./16-pairing.md) 对**所有长度及所有标记**都成立。

以下两份给出直接从合并、分裂规则出发的代数证明。本篇处理含单位或二次标记的部分，下一篇解剩余的纯点项。证明不需要先知[第十五份](./15-annihilation.md)的几何消失。

## 一　对数中只有三种项

先不固定权 n。令左边投影前的创生级数为 $\mathcal F$，则
$$
   \log\mathcal F=C(s,P)+\sum_i U_i\mathcal J_i(s,P)
                        +\tfrac12\sum_{i,j} \mathcal B_{ij}(s,P) X_i X_j.
                                                                    \tag{3}
$$
写 $A_i=i\mathcal J_i$，定义
$$
 V_j=\frac j2\sum_{p+q=j}P_pP_q-j\sum_{i\ge1} A_i P_{i+j},\qquad
 \mathcal D=\partial_s+\sum_j V_j\partial_{P_j}.
$$
沿这个导子有
$$
 \mathcal D A_i=\frac i2\sum_{p+q=i}A_pA_q-i\sum_{j\ge1} A_{i+j}P_j,\qquad
 A_i(0,P)=1/i.                                                     \tag{4}
$$
另两项满足
$$
 \mathcal B_{ij}=\partial_{P_j}\mathcal J_i,\qquad
 \mathcal D C=12\sum_{i,j}ij P_{i+j}\mathcal B_{ij},
           \qquad C(0,P)=\sum_jP_j.                                \tag{5}
$$

逐项核对。令 H 表示 (3) 的右边。在 $e^{-H}\partial e^H$ 中，一阶微分只作用于 H，二阶微分另加两份一阶微分之积。单位与单位合并给 (4) 第一和。一枚单位分出单位与点给第二和。由单位与点合并、点分出两个点所得的输运项移到左边，正是 $\sum V_j\partial_{P_j}$。这些合并里还剩一个混合二阶导数，纯点贡献为 $\sum ij P_{i+j}\partial_{P_j}\mathcal J_i$。两枚二次合并给另一个二阶导数，纯点贡献为 $\tfrac{22}2\sum ij P_{i+j}\mathcal B_{ij}$。这解释了 (5) 中十二的来源。

全部含两枚二次字母的项给出
$$
\begin{aligned}
\mathcal D\mathcal B_{ih}
={}&-A_{i+h}
 +\sum_{p+q=i}q A_p\mathcal B_{qh}
 +\sum_{p+q=h}q A_p\mathcal B_{iq}\\
 &-\sum_{j\ge1}P_j\left((i+j)\mathcal B_{i+j,h}
                          +(h+j)\mathcal B_{i,h+j}\right)
 +\sum_{p,q\ge1}pqP_{p+q}\mathcal B_{pi}\mathcal B_{qh}.
\end{aligned}                                                       \tag{6}
$$
这里依次是一枚单位分出两个二次、单位与二次合并、二次分出二次与点、两枚二次合并。没有其余类型。对 (4) 除以 i 再对 $P_h$ 微分，注意导子 $\mathcal D$ 中的 $V_j$ 也要微分，便得 (6) 的同一右端，其中 $\mathcal B_{ij}$ 换成 $\partial_{P_j}\mathcal J_i$，最后一项按原顺序写作
$\sum_{p,q}pqP_{p+q}(\partial_{P_h}\mathcal J_p)(\partial_{P_q}\mathcal J_i)$。
若该导数矩阵对称，两式完全一致。下文直接算出它对称。初值 $\mathcal B=0$，故取此导数和 (5) 的解代入 (3) 即得到原问题的解。按 s 次数递推给出唯一性。

## 二　一个正负幂同时演化的形式坐标

把 (4) 及点变量的输运合为
$$
 \ell(z)=\sum_{i\ge1} A_i z^i-\sum_{j\ge1} P_j z^{-j},\qquad
            \mathcal D\ell=z\partial_z(\ell^2/2).
                                                                    \tag{7}
$$
以下 Laurent 计算可以先截断点变量的总权，再逐权恢复。负幂部分因截断而有限，且所有负幂项均含点变量。

设
$$
 Y=-a\sum_{j\ge1} L_j v_j,\qquad v_j=P_j e^{jY},\qquad
       z=e^{-Y} w(1-w)^s .
$$
第一组式子由点变量次数递推，Y 的常数项为零。最后一式在 $w=0$ 附近作形式反演。再写
$$
 h_j(w)=-\sum_{r=0}^j \binom{bj-r-1}{j-r}w^{-r},\qquad
 H(w)=\sum_{j\ge1}v_jh_j(w).
$$
这里 H 重新用为 Laurent 多项式的记号。令 $\tau=w(1-w)^s$。第十二份第二节的反演给
$$
 -\log(1-w)=\sum_{i\ge1}\frac{L_i}{i}\tau^i,\qquad
 h_j(w)=-\tau^{-j}-j\sum_{i\ge1} B_{ij}\tau^i .                      \tag{8}
$$
第二式也可在该节的两变量级数中直接取系数。写 $\eta=y(1-y)^s$，将该级数改写为
$$
 \log(1-\eta/\tau)-\log(1-y/w)+\log(y/\eta).
$$
第一项在 $\eta^j$ 上给 $-\tau^{-j}/j$，第二项由反演给上述和式的 $r>0$ 部分除以 j 且取反，第三项给 $sL_j/j$，正是缺少的常数。

我们断言
$$
            \ell(z)=-\log(1-w)+H(w),\qquad
  A_i=e^{iY}\left(\frac{L_i}i-\sum_{j\ge1} j B_{ij}v_j\right).       \tag{9}
$$
(8) 给第二式及 (7) 指定的负幂部分。

证明第一式满足所需方程。置
$$
            \xi=z e^{s\ell}=w\exp(sH(w)-Y).
$$
由 $h_j(1)=-bL_j$、$h_j(\infty)=-sL_j$ 知
$$
                      s H(1)=Y=b H(\infty).
$$
因此 $\xi(1)=1$，且 $\xi/w$ 是 $w^{-1}$ 的级数，按点变量总权截断后为多项式，模点变量为一。写
$$
 p(\xi)=\log\frac{1-w}{1-\xi}-H(w).
$$
由于 $\xi(1)=1$，商 $(1-\xi)/(1-w)$ 在每阶只含 $w^{-1}$ 的非负幂。又在无穷远，上式常数为 $Y-bH(\infty)=0$。将 w 作为 $\xi$ 的函数逐阶求逆，得 $p(\xi)=\sum_{j\ge1}p_j\xi^{-j}$。每个 $p_j$ 的点权不低于 j，因每一份 $v_i$ 至多带来 i 次负幂，逆换元同样满足此界。

在 $s=0$ 时 $p_j=P_j$。因此可用这批 $p_j$ 作坐标，先保持 $p_j,z$ 不变对 s 微分。由
$$
                \ell=-\log(1-\xi)-p(\xi),\qquad \xi=z e^{s\ell}
$$
消去 $\xi$ 的两种微分，即得该导子作用于 $\ell$ 的结果为 $\ell z\partial_z\ell$。比较负幂，作用于 $P_j$ 恰为 $V_j$，所以导子就是 $\mathcal D$。比较正幂，得 (4) 和正确初值，证毕。

## 三　对称导数

置
$$
            M=1+a\sum_j jL_jv_j .
$$
在 s 固定时，$dv_j=e^{jY}dP_j+jv_j\,dY$，故
$$
        M\,dY=-a\sum_j L_j e^{jY}dP_j .
$$
微分 (9) 的第二式，得
$$
 e^{-iY}dA_i
    =-\sum_j jB_{ij}e^{jY}dP_j+
                \left(L_i-\sum_j j(i+j)B_{ij}v_j\right)dY .
$$
括号恰为 $L_i M$。代入上式，使用 $(i+j)B_{ij}=-a L_iL_j$ 即得
$$
          \boxed{\quad
             \partial_{P_j}\mathcal J_i=B_{ij}e^{(i+j)Y}.
          \quad}                                                    \tag{10}
$$
这也给出了 (6) 需要的对称性。余下只有一条纯点方程，见[下一份](./32-jacobian.md)。
