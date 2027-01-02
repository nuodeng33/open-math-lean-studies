# 588　秩一迹一仿射丛，任意次数上的型别价格

完全按工作册 1728–1734 的球。取光滑射影 $X^n\hookrightarrow\mathbf P^r$，极化类为 $h$，置
$$
  Y=X\times\mathbf P^{r\vee},\quad u=c_1(\mathcal O_{\mathbf P^{r\vee}}(1)),\quad
  D=\{(x,\xi):\xi(x)=0\},\quad U=Y-D,\quad q:U\to X.
$$
$D$ 光滑，$\mathcal O_Y(D)=\mathcal O(1,1)$ 很丰沛。$U$ 是迹一矩阵图，$\|z\|$ 指矩阵的 Frobenius 范数。它恰为用标准张量积度量的 $|s|^{-1}$，其中 $s$ 是迹截面。若换为 [第 583 页](./583-pole-line.zh.md) 的以 $s$ 为首坐标的度量，二者只差一致有界倍数。取上界时先在常数倍大球实现再限制，取下界时先缩到常数倍小球。因 $q$ 在每个矩阵半径 $R>1$ 的开球截部仍给上同调同构，不会丢失任何次数。以下写 $U_R=\{\|z\|<R\}$，$1\le p\le n,\ k=n+r-p$。

**下界。** 对 $U_R$ 上任一有效解析 $k$ 维循环 $Z$，写 $[Z]=q^\ast v$。则 $R$ 充分大时
$$
          \sum_j R^{|j|}\,\|v^{p+j,p-j}\|
                    \le C\,\frac{\operatorname{Vol}_{2k}(Z)}{R^{2k}}.             \tag{1}
$$
不要求 $v$ 本原，也允许取带号实循环用总绝对质量。

取任一 $\theta$，类在 $X$ 上型为 $(n-p+j,n-p-j)$，用光滑闭代表。取 $Y$ 上的类
$$
                   \Theta=\theta\sum_{i=0}^r(-h)^i u^{r-i}.
$$
它是 $(k+j,k-j)$ 型。$D$ 是 $\ker(\mathbf C^{r+1\,\vee}\otimes\mathcal O_X\to\mathcal O_X(1))$ 的直线射影丛，故按总陈类 $(1+h)^{-1}$ 的射影丛关系 $\Theta|_D=0$。又 $\int_Y q^*v\,\Theta=\int_X v\,\theta$，此处 $q$ 延为第一投影。用 [第 586 页](./586-pole-frequency.zh.md) 的第一、二节，$j=0$ 时直接用紧支提升，选定有限基即得 (1)。

**上界。** 固定充分高的原始嵌入使 $H^2(X,\mathcal O_X(1))=0$，于是 $H^2(Y,\mathcal O_Y(D))=0$。若 $v=v_1\cdots v_p$，每个 $v_i$ 是 $X$ 上的整二次类，则存在有效整解析循环，类正是 $q^\ast v$，满足
$$
             \frac{\operatorname{Vol}_{2k}(Z)}{R^{2k}}
                  \le C\prod_i (1+\|v_i\|+R\|v_i^{0,2}\|).                     \tag{2}
$$
由 [第 585 页](./585-pole-price.zh.md) 在 $Y$ 上对第一投影的拉回直接取得。把任一 $v_i$ 换为相反数，右端不变，仍取有效循环。于是**每一项的正负号可分别实现**，在上界中允许随球改变分拆。

例如 $p=1$，整格上非零 $v$ 的最小归一价格恰为 $\asymp\|v\|+R\|v^{0,2}\|$，取何整倍数都没有数量级上的改进。若只需有理线上某个非零代表，先取格内最短整生成元即可。这里 $U_R$ 的整同调没有额外边界来源，故结论覆盖该射影簇的全部二次位置。
