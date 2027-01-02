# 二次切面整分拆三　将例外余项按底维数消到零

沿[第一](./tangent-motive-I.zh.md)、[第二](./tangent-motive-II.zh.md)份。记吹起为 $p_X:\widetilde X\to X$、$p_D:\widetilde D\to D$，例外包含为 $j_X:E\to\widetilde X,\ j_D:J\to\widetilde D$。固定任意额外光滑射影簇 $W$，下文所有簇和运算均附上 $W$，记号省略。取整 Chow 群，按各映射自身的位移使用，合并所有次数记为 $\operatorname{CH}$。

## 一　总空间的两种基

按主册 1766 的 $\Phi$ 给
$$
  \operatorname{CH}(\widetilde D)
        =\bigoplus_{i=0}^{2r-1}\operatorname{CH}(\widetilde X)
                               \ \oplus\operatorname{CH}(\widetilde\Delta).
                                                                    \tag{1}
$$
普通 $i$ 位在此按乘 $a_i(y)$ 编号，对应主册 $B_{2r-1-i}$。$T$ 按第二份第一节选同一个 $\rho$。对普通项再用光滑中心的[整吹起公式](https://doi.org/10.1007/978-1-4612-1700-8)：
$$
      \operatorname{CH}(\widetilde X)
          = p_X^*\operatorname{CH}(X)
            \ \oplus\!
              \bigoplus_{a=0}^{2r} j_{X*}\big(H^a\operatorname{CH}(Z)\big).
$$
相对超面原为 $H-\ell$，换为 $H$ 仍是单位三角基。对判别式项按第一份取
$$
         \operatorname{CH}(\widetilde\Delta)
            = P_\Delta(W)\ \oplus\!\bigoplus_{i=0}^{2r-1} U_i(\operatorname{CH}(Z)).
$$
这里 $P_\Delta(W)$ 表第一份幂等投影在该乘积上的像。将 (1) 中所有 $p_X^*$ 与 $P_\Delta(W)$ 项合记为 $L_0$，余下的 $j_{X*}H^a$ 与 $U_i$ 项合记为 $L_1$。

另一面，$D$ 上方的中心 $Z\times Q_y$ 在 $D$ 内光滑、余维 $2r+1$，例外是 $J=Z\times M$。故
$$
    \ker p_{D*}=j_{D*}\ker(\mathrm{id}_Z\times\pi_y)_*,\qquad
    j_{D*}\text{ 在这个核的源上单射}.                                \tag{2}
$$
确实相对超面为 $H-\ell$，第二份末段给出的两种写法均可使用。

补充所用吹起公式的一种直接推导。对任意光滑中心余维 $c$ 的吹起，推前被拉回分裂；推前核因开部同构由例外推来。例外投影用次数 $0,\ldots,c-1$ 的射影丛基。最高项经余交公式可换成从原空间拉回的中心推前，加上例外内较低的项，因为余丛为法丛拉回模去重言线，其顶陈类首系数为一。故对推前核只需 $0,\ldots,c-2$。这些项经例外包含推前后仍独立，因为再限制回例外即乘相对超面的负值，在这段次数单射。这同时证明 (2)。

## 二　核对从第二份通用关联映到 (1) 的全部坐标

对任一 $z\in\operatorname{CH}(Z)$，按 $J=Z\times M$ 取外积。投到 (1) 的分解后，
$$
 \begin{aligned}
 j_{D*}\big(z\,H^a a_i(y)\big)
                   &\longleftrightarrow
                         j_{X*}(z\,H^a)\quad\text{在第 }i\text{ 个普通项},\\
 j_{D*}\big(z\,T(\gamma)\big)
                   &\longleftrightarrow
                         U_\gamma(z)\quad\text{在判别式项}.
 \end{aligned}                                                        \tag{3}
$$
第一行由 $\widetilde D\to\widetilde X$ 平坦、普通运作类与闭包含推前的相容性得到。第二行由旗标丛的光滑拉回、同一运作 $\rho$ 与推前相容得到；在例外上所选运作类来自 $Q_v$ 上同一个通用旗标簇。这里没有要求 $v$ 的方向在例外之外一般。

因此，第二份中的 $A'$ 项若直接按 $j_{D*}$ 推上去，按 (3) 恰给 $L_1$ 的原直和坐标。还须检验 **$s(\beta)$ 中减掉的 $B$ 项**，不能直接忽略。

* 对 $T(\eta_v),T(o_v)$，其在 $L_1$ 上的分量是 $U(RU)^{-1}R U_\gamma(z)$，由第一份式 (2)、(3)，各项均带一份以上 $\ell$。
* 对 $H^{2r+1}a_i(y)$，用 $k:Z\to X$ 的余交等式
$$
            p_X^*k_*z
                    =j_{X*}\left(z\sum_{a=0}^{2r+1}
                                    H^a\ell^{2r+1-a}\right).
$$
确实余丛是 $L|_Z$ 张上 $V/\mathcal O_{\mathbf P(V)}(-1)$，其顶陈类正是所示和。把最后一项单独移出，除一份 $p_X^*k_*z$ 归入 $L_0$ 外，在 $L_1$ 里的余项也全带正次 $\ell$。

在 $W$ 上进行比较时，所有 $z$ 允许是整份 $\operatorname{CH}(Z\times W)$ 中的类，所乘 $\ell$ 仍只从 $Z$ 拉来。

## 三　把总空间的例外核整消去

用第二份的 $s$ 将 (2) 的源与 $L_1$ 按 $A'$ 同一编号。由 (3) 及上节两项修正，得到
$$
      L_1\xrightarrow{\ j_{D*}s\ } L_0\oplus L_1
                       \xrightarrow{\ \operatorname{pr}_{L_1}\ }L_1,
           \qquad \operatorname{pr}_{L_1}j_{D*}s=1+N .
$$
每个 $N$ 的矩阵项在各分量间只乘一份无常数项的 $\ell$ 整多项式；在第二份对 $B$ 的投影只取固定整数，未施加 $Z$ 上的其它操作。故 $N^{\dim Z+1}=0$，任意额外试验 $W$ 不影响该指数。因此 $1+N$ 有整逆。也就得到
$$
          \operatorname{CH}(\widetilde D)= L_0\oplus\ker p_{D*}.
$$

于是 $p_{D*}$ 在 $L_0$ 上是同构。具体正向先在普通部分用 $p_X^*$、在判别式部分用第一份的补投影，按 (1) 的正向送到 $\widetilde D$ 再推前。逆向可先拉回至 $\widetilde D$，在 (1) 中减去
$$
                    j_{D*}s(1+N)^{-1}\operatorname{pr}_{L_1}
$$
所给的那一份，再投回 $L_0$。这些运算均来自整系数实际对应，或由主册 1766 和任意乘积相容性给出对应。由 Manin 恒等原理，得到第一份 (1) 第二行的整 Chow 动机分解。
