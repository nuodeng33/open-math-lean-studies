# 去掉零系数五　有理 Chow 群的精确商在附乘后仍成立

沿[第一份](./free-kernel-I.zh.md)至[第四份](./free-kernel-IV.zh.md)，$h=c_1(L^2)$，$R$ 是任意非空光滑连通复拟射影簇，$t=\dim R$。以下各群均取有理系数。令 $0\le p<d$，$a=N-d+p$。有实际双向操作给出的同构
$$
 \boxed{\quad
   \mathrm{CH}^{a-1}(\widetilde D_0\times R)^{\iota=-1}
     \simeq e\mathrm{CH}^{a-1}(V^\circ\times R)
     \simeq
    \frac{\mathrm{CH}^{p}(S\times R)}
         {h\cdot\mathrm{CH}^{p-1}(S\times R)} .
 \quad}                                                               \tag{1}
$$
全部操作对 $R$ 只取恒等。这里包括 $p=0$，右侧分母为零。以下在图式中通常省去 $\times R$。

## 一　逐行交换与两次 Cayley

对 $I=[N]$ 或 $I=[N]-\{j\}$，记 $m=|I|$，$\epsilon=N-m$。按主册 1776 逐行取反号，及 1777 第二节的边界局部化，得到
$$
       e_I\mathrm{CH}^{a-\epsilon}(U_I\times R)
                 \simeq\mathrm{CH}_{d-p+t+\epsilon}(\Delta_I\times R).
$$
这是逐行在剩余方程与 $R$ 的积上使用同一带支撑操作。全表的有限余项乘 $R$ 后维数至多 $t$。单删时 $\Delta_I-S$ 乘 $R$ 后维数至多 $1+t$。两者均低于所取维数，故该维数及高一维的全部整子簇都在 $S\times R$ 内，主除子关系也完全一致。遂得
$$
       L_I:\mathrm{CH}^{p-\epsilon}(S\times R)
                    \xrightarrow{\sim}e_I\mathrm{CH}^{a-\epsilon}(U_I\times R).
$$
正向恰用第二份的解消图、拉回与自由直线乘积，因该图逐枚读回后给恒等。

为明确 Cayley 的 Chow 操作，在主册 1779 第二节的一般图中，记底为 $B'$，线丛为 $L'$，$f:H'\to B'$ 是 Cayley 超曲面投影，$F$ 是秩 $l$ 的零集，$i:F\hookrightarrow B'$。记 $q:F\times\mathbf P^{l-1}\to F$、$j:F\times\mathbf P^{l-1}\hookrightarrow H'$，射影超面类为 $z$。则
$$
 \mathrm{CH}^b(H')=
    \bigoplus_{k=0}^{l-2} z^k f^*\mathrm{CH}^{b-k}(B')
            \oplus j_*q^*\mathrm{CH}^{b-l+1}(F).                       \tag{2}
$$
在 $B'-F$ 用射影丛公式及开限制满射，剩余项在 $F$ 上，形如 $j_*(z^kq^*\alpha)$。超额线为 $q^*(L'|_F)\otimes\mathcal O(1)$，故
$$
       f^*i_*\alpha=j_*\big((z+q^*c_1(L'))q^*\alpha\big).
$$
由此消去 $1\le k\le l-1$，最高只用到普通项中的 $z^{l-2}$。自交及法丛逆陈式使 $(-1)^{l-1}q_*j^*$ 在新增项上互逆，且在全部普通项上为零。普通项独立由 $f_*z^{l-2}=1$ 和 $f_*z^k=0$（$0\le k<l-2$）从最高项依次推出。

记 $H_I$ 中的两支分别为 $j_U,q_U$ 与 $j_V,q_V$。任意附乘光滑底时，与 $W$ 再相乘的 Chow 群自由由 $1,\eta$ 两列生成，因为 $W\to\mathbf P^1$ 是仿射直线丛且 $\eta=-2H_u$。因此第一份第二节的普通项比较不变，来自 $R$ 的非负余维仅会降低两枚射影指数之和。得到
$$
 C_I=q_{U*}j_U^*j_{V*}q_V^*:
  e_I\mathrm{CH}^{a-1-2\epsilon}(V_I\times R)
       \xrightarrow{\sim}e_I\mathrm{CH}^{a-\epsilon}(U_I\times R).
$$
确切逆为 $(-1)^{N+m-1}q_{V*}j_V^*j_{U*}q_U^*$，两枚单位号分别由 (2) 中 $l=N+1,m$ 给出。特别是全表时乘 $-1$。

## 二　开限制

从 $V\times R$ 到 $V^\circ\times R$ 的限制满，核由各 $F_j\times R$ 上的循环推前之和给出。这里直接用 Chow 局部化和一枚整子簇必在某个 $F_j\times R$ 内，不涉及相交部分的高次 Chow 群。取 $e$ 后，每枚 $F_j$ 用的是单删的 $V_I$ 与新位置的 $\eta_j$。第一份第三节的交换方块一边是真横截，另一边是射影丛与闭嵌入推前的复合，故精细 Gysin 给出相同的等式。第二份第二节在源上取 Cartier 除子的论证和推前积分也在 Chow 中原样成立。于是每个边界经 $L^{-1}C$ 后给的恰是
$$
                  -2h\cdot\mathrm{CH}^{p-1}(S\times R).
$$
这里两次用到 $2$ 的可逆性。末后由第四份的有限平展商，在全负号上换到二盖。而 $\mathrm{CH}^{a-1}(D_0\times R)$ 未必为零，故 (1) 的第一项保留反号。

具体而言，$\mathrm{CH}^{a-1}(D_0\times R)=\mathrm{CH}^{a-1}(R)$，因为先在 $\mathbf P(K)\times R$ 展开，超面类由判别式平凡化二倍，常数项有任一 $D_0$ 上点给出的左逆。正号部分是这份普通项。故完整式为
$$
    \mathrm{CH}^{a-1}(\widetilde D_0\times R)
       \simeq \mathrm{CH}^{a-1}(R)
                \oplus \mathrm{CH}^{p}(S\times R)/
                          h\mathrm{CH}^{p-1}(S\times R).
$$
当 $R$ 为点或 $\dim R<a-1$ 时，整群只剩反号。此结论只给有理等价的精确商，不断言每个最低权霍奇类已经有循环代表。
