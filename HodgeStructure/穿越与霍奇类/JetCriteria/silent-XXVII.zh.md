# 两个有限局部代数，让零次与一次在任一截断精确停止

**工作手证，待独核。** 这一步用于 [XXVI](./silent-XXVI.zh.md) 中尚未处理的 $w>2b$。仅本页所有代数都在 $k=\overline{\mathbb Q}$ 上，记 $D(A)=\widehat{\rm dR}_{A/k}$，$D_j(A)=D(A)/F^j$。在有限局部代数有增广 $A\to k$ 时，相对截断为映到 $k$ 的核。以下对每个 $\ell\ge1$ 分别构造两份代数。

## 一　零次

有有限局部代数 $A$ 及其一枚非零极大理想元素 $u$，使
$$
       u\in\operatorname{im}[H^0D_\ell(A)\to A],\qquad
       u\notin\operatorname{im}[H^0D_{\ell+1}(A)\to A].              \tag{1}
$$
在 [I](./silent-I.zh.md) 中用深度 $d=\ell-1$ 的树，$A=k[x]/I$，$u$ 为根多项式 $F$ 的剩余类。$d=0$ 用单叶、$F=x,\ I=(x^2)$。应用 [V](./silent-V.zh.md) 第二节的 $\lambda_d,\rho_d$，其中全部系数均可取有理数。若有后一种提升，由导出到普通无穷小滤过的比较，取得环境函数 $G$ 满足
$$
                    G\equiv F\bmod I,\qquad dG\in I^\ell\Omega^1.
$$
但 $1=\lambda_d(G)=\rho_d(dG)=0$，矛盾。

为证第一种提升，不可直接在这个通常非完全交的 $A$ 上以普通理想幂代替导出滤过。先按 [II](./silent-II.zh.md) 加入所有独立参数，记
$$
                  S=k[\alpha],\qquad R=S[x],\qquad
                  J=(g_1,\ldots,g_s)\subset R .
$$
在 $k[x]$ 上，$\alpha\leftrightarrow g$ 是三角多项式换元，所以 $J$ 由一列正则序列给出。相对 $S$ 微分时，根多项式满足 $dF\in J^d\Omega^1_{R/S}$，因为每一项用到一路上 $d$ 枚导子因子。

此处 $D(R/J\,/S)/F^\ell$ 可按普通无穷小截断计算，即第 $j<\ell$ 项为 $\Omega^j_{R/S}/J^{\ell-j}$。具体取加内次负一变量 $\epsilon_i$、$\delta\epsilon_i=g_i$ 的相对半自由 Koszul 分辨。总代数到所写普通截断的映射取 $\epsilon_i=0,d\epsilon_i=-g_i$，因 $\delta d\epsilon_i=-dg_i$，与总微分相容。普通一边的滤过使 $J$ 的次数加形式次数计作总级。
在形式级 $r$ 的分次上，左边按 $d\epsilon$ 的个数再过滤。固定 $i$ 枚后，只有原 Koszul 分辨的系数微分，取同调后系数成为 $R/J$。映射即将 $i$ 次对称幂按基映到 $J^i/J^{i+1}$，由正则序列性为同构，或直接用 $g$ 为独立变量。故该比较是分次拟同构，有限截断得证。这一论证不用 $R/J$ 在 $S$ 上平坦。

于是 $F$ 给普通截断中的一枚零次闭元，取回导出截断后再沿 $S\to k$、$R/J\to A$ 令 $\alpha=0$，由函子性得到 (1)。常数增广分裂，故也有相对提升。

## 二　一次

有另一有限局部代数 $B$ 及一枚非零类 $\beta\in H^1D_2(B)$，使
$$
 \begin{split}
        \beta&\in\operatorname{im}[H^1(F^1D(B)/F^{\ell+1})\to H^1D_2(B)],\\
        \beta&\notin\operatorname{im}[H^1D_{\ell+2}(B)\to H^1D_2(B)] .
 \end{split}                                                       \tag{2}
$$
在 [VII](./silent-VII.zh.md) 取 $a=\ell+1$，$d=2\ell-1$。记相应的 $k[x]$、$I$、$F$ 及原点极大理想 $\mathfrak m$。取 $M$ 使 $\mathfrak m^{M-1}\subseteq I^{d+2}$，例如先用每个叶变量的平方在 $I$ 中得到某个 $\mathfrak m^c\subseteq I$，再取 $M=1+c(d+2)$。

令
$$
       B=(k[x]/\mathfrak m^M)\times_{k[x]/I}(k[x]/\mathfrak m^M).
$$
由 VII 第三节仿射构造，沿原两支纤维积到 $B$ 的映射取得 $F^1D(B)/F^{\ell+1}$ 的一份总次一闭提升。记它在 $H^1D_2(B)$ 中的像为 $\beta$。前述仿射构造的两支分别给 $0,dF$，这里使用其**零形式项为零**的代表，即首个形式分次的两支限制有明确指定。

若 $\beta$ 能从 $H^1D_{\ell+2}(B)$ 提升，沿
$$
           k[x,y]\to B,\qquad x\mapsto(x,x),\
                        y_j\mapsto(0,g_j),\qquad J=\ker
$$
转为普通无穷小截断。得环境多项式一形式 $\gamma$，且 $d\gamma\in J^\ell\Omega^2$。其模 $B$ 的一形式与前段代表相差一个 $dB$ 元，因 $H^1D_2(B)=\Omega^1_{B/k}/dB$，这也可从两级滤过及仿射性读出。选取该函数的环境提升并扣去其微分，故可设两份端点
$$
       \gamma(x,0)\equiv0,\qquad
       \gamma(x,g(x))\equiv dF\qquad\bmod\mathfrak m^{M-1}\Omega_x^1 ,
$$
此处均为代入的拉回。端点普通微分模 $\mathfrak m^M$ 的误差至多降低一次。

沿 $y=tg(x)$ 作多项式代入。每个 $J$ 元的常数项与整式在 $t=1$ 的值都在 $\mathfrak m^M$ 中，二次以上的系数都在 $I^2$ 中，故一次系数也在 $I^2$ 中。于是
$$
       \gamma=\gamma_x+h\,dt,\qquad h\in I[t],\qquad
                      \partial_t\gamma_x-d_xh\in I^{2\ell+1}\Omega_x^1[t].
$$
最后多的一份 $I$ 来自任一 $dy_i$ 的 $dt$ 项。对 $t$ 从零积至一，结合端点误差，得
$$
            G=F-\int_0^1h\,dt\equiv F\bmod I,\qquad
                                 dG\in I^{d+1}\Omega_x^1 .
$$
再次以 V 的 $(\lambda_d,\rho_d)$ 得矛盾，故 (2) 成立，也证明 $\beta$ 非零。

两种构造都在 $k$ 上有限生成且有限维，作为零维试验无须利用纤维积图外的射影空间。它们没有要求任何实际正维参数上出现相同的奇点。
