# 尖点整核（四）一张覆盖所需的皮卡数增量由固定挠元和扭线丛决定

**工作手证，待复核。** 沿 [II](./cusp-II.zh.md)、[III](./cusp-III.zh.md)，取 $\Lambda=\{1\}$，$X_0/k$ 连通，$X=X_{0,\mathbb C}$，$n=\dim X\ge3$。本页把主册 W1125 的覆盖价格接到 W1398 的整核，取前者的有理 Betti 代数类版本，全篇不使用数值等价。

## 一　整群上可做的两种运算

令 $R_m=D_\mathbb C[m]^G$。除整 Adams 运算，使用一份来自 $X_0$ 的线丛 $L$ 的扭转
$$
                  \mathcal T_L(x)=x\,[\operatorname{pr}_X^*L].
$$
此处是 $X\times T_\mathbb C$ 上的普通乘法。取有限个 $k$ 线丛 $L_1,\ldots,L_\rho$ 使各 $c_1(L_i)$ 张满 $A^1(X)$，例如把复模型的线丛专门化到 $k$。也可直接使用所有 $k$ 线丛。写
$$
      E_j=\prod_{\substack{0\le q\le n\\q\ne j}}(\psi^2-2^{q+1}),
 \qquad
      B_p(m)=\sum_i E_p(\mathcal T_{L_i}-1) E_{p-1} R_m
                  \quad(1\le p\le n).
$$

对任一素数 $\ell$ 及所有充分大的 $s$，有
$$
       \boxed{\quad
      \dim_\mathbb Q A^1(X)A^{p-1}(X)
           =\log_\ell\frac{\#B_p(\ell^{s+1})}{\#B_p(\ell^s)} .\quad}      \tag{1}
$$
乘积指全部乘积的有理张成。这里充分大的 $s$ 可依赖原簇及所选线丛。

证明用 $M=\Gamma_k$。由 II 的整外积坐标，$R_m=M/mM$，$\mathcal T_L$ 就是乘 $\exp(c_1(L))$，Adams 作用为 $A_2$。所有算子都已定义在 $M$ 上。在 $M_\mathbb Q$ 上，$E_j$ 是到余维 $j$ 的投影乘一个非零整数。因此
$$
         E_p(\mathcal T_L-1)E_{p-1}
$$
在有理化后是从余维 $p-1$ 乘 $c_1(L)$ 向余维 $p$ 的映射乘一个非零整数，其它来源与落点都为零。于是整像和 $B_p\subset M$ 的秩为左边所述维数 $u_p$。而 $B_p(m)$ 正是 $B_p$ 在 $M/mM$ 中的像。设 $B_p\hookrightarrow M$ 的非零 Smith 因子为 $s_j$，则
$$
                 \#B_p(\ell^s)=\ell^{\sum_{j=1}^{u_p}
                                   \max(0,s-v_\ell(s_j))}.
$$
从 $s$ 达到各 $v_\ell(s_j)$ 的最大值起得 (1)。$u_p=0$ 时所有 $s$ 可用。

## 二　价格

照 III 取 $N_p(m)=\#\ker(\psi^2-2^{p+1}\mid R_m)$。定义
$$
 v_p(s)=\log_\ell\left(
              \frac{N_p(\ell^{s+1})}{N_p(\ell^s)}
              \frac{\#B_p(\ell^s)}{\#B_p(\ell^{s+1})}
                           \right).
$$
在 III 的显式下界 $s\ge\max_p v_\ell(d_p)$ 后，它从上往下趋稳至
$$
            v_p=\dim_\mathbb Q A^p(X)/(A^1(X)A^{p-1}(X)).
$$
这既由 (1) 和 III 得出，也由 Smith 因子式看出单调性。目标是在一张光滑连通射影有限平坦覆盖 $f:Y\to X$ 上用除子乘积的线性推回同时实现所有代数类，即 $f_*\mathbb Q[A^1(Y)]=A(X)$。由主册 W1125–1127，所需的最小 $\rho(Y)-\rho(X)$ 是
$$
           \boxed{\quad \min\left\{r\ge0:
                 \binom{r+p-1}{p}\ge v_p\quad(1\le p\le n)\right\}.\quad}
$$
因此前述任一合法截断的 $v_p(s)$ 已给一份可实现的皮卡数增量上界，充分深时同时最优。也可以只取一次 $s=0$，在除去有限多个素数后即同时最优。被除去的素数来自 $d_p$ 与上面各整像的非零 Smith 因子。第二类尚无只用 $n$ 给出的除外表。

若在每个 $\ell>n+1$ 先选 $r_\ell$ 为模 $\ell$ 的乘法群生成元，统一把 $E_j,N_p$ 中的 $2$ 改为 $r_\ell$，则 $s=0$ 对所有这些素数都给上界。原因是各特征根的差都为单位。除去有限多个素数后，连最优值也与 $r_\ell$ 的选择无关。事实上在 $\mathbb Z_{(\ell)}$ 上，$M$ 由这些算子分为 $M_{(\ell)}\cap A^p$ 的直和，$E_j$ 与相应有理投影只差一个单位。所用整像局部化后便是以 $c_1(L_i)$ 乘这些格所得的像。除原来有限多个坏素数以外，以 $2$ 算过的投影也只差单位，因而结论相同。

## 三　不选线丛时能恢复什么

按 II 末节的商环结构，$R_{\ell^{s+1}}\to R_{\ell^s}$ 在尖点挠元上为乘 $\ell$，在整格商环上正是自然约化，故为环同态。于是
$$
       \left(\varprojlim_s R_{\ell^s}\right)\otimes_{\mathbb Z_\ell}\mathbb Q_\ell
                        \simeq A^\bullet(X)\otimes_\mathbb Q\mathbb Q_\ell.
$$
分次是 $\psi^2$ 的特征值 $2^{p+1}$ 所给。这里右边乘积成立，所用乘法来自原簇 $K_0$ 的整作用与那份指定生成元。若只保留挠群和 Adams 运算，则本页只从它们得到各次的维数；本页没有声称由裸挠群能重构交环。
