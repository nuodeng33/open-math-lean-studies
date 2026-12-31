# 任意原簇乘很一般超曲面的全部中间坐标与低次坐标

取[第 84 份](./84-hypersurface-slant.zh.md)的 $P=\mathbb P^{m+1}$，$Y$ 为很一般 $d\ge m+2$ 次超曲面。设 $h$ 为 $Y$ 上的超平面类，$W=\ker(H_m(Y,\mathbb Z)\to H_m(P,\mathbb Z))$。本页不改变原簇 $X$ 的任何性质。

$Y$ 的整上同调无挠。低于中次由弱 Lefschetz，高于中次由对偶，中次的挠由低一次整同调无挠排除。除开中次，每个偶次 $2j$ 仅有一个坐标。低次取 $h^j$，高次取 $\eta_j$，其中
$$
             \int_Y\eta_j h^{m-j}=1,\qquad h^j=d\eta_j
                                \quad(2j>m).
$$
当 $m$ 偶数，$h^{m/2}$ 生成 $W$ 的整零化子，因为 $H_m(Y)\to H_m(P)$ 整满射。对 $H^m(Y,\mathbb Z)\to W^\vee$ 任取一份整截面，像记 $T$。当 $m$ 奇数，$T=H^m(Y,\mathbb Z)$。这里没有把 $T$ 假定为与环境正交的整格。

## 1　任意系数的上界

将 $\alpha\in N^r H^k(X\times Y,A)$ 展开为
$$
    \sum_{2j\le m} a_j\boxtimes h^j\ +\
    b\ +\
    \sum_{2j>m} a_j\boxtimes\eta_j,\qquad
               b\in H^{k-m}(X,A)\otimes T.
$$
则
$$
               b\in N^r H^{k-m}(X,A)\otimes T,\qquad
               a_j\in N^{r-j}H^{k-2j}(X,A).                         \tag{1}
$$
而且 $b$ 与所有低次坐标 $2j\le m$ 可在此界内独立达到。对高次坐标有 $d$ 倍的同样结论，顶次 $j=m$ 无需此倍数。

确实第 84 份给出 $b$ 的每个坐标，反向用 $X$ 上的支撑乘整个 $Y$。高次各 $a_j$ 用 $h^{m-j}$ 再推至 $X$。取与原支撑合适相交的一般超平面，支撑余维增加 $m-j$ 后再减去 $m$，得到所需余维。反向 $d\eta_j=h^j$ 有余维 $j$ 的真支撑，顶次直接取一点。

低次先减去已经支撑的 $b$。在参数空间将 $Y$ 特化到包含一份线性 $\mathbb P^j$ 的**光滑**超曲面 $Y_0$，其中 $2j\le m$。在该线性空间外用 Bertini，在其上有 $m+1-j>j$ 个独立法向偏导，一般时无共同零点。这些光滑目标都存在。支撑可由相对 Hilbert 多截面特化，中心类仍有同余维支撑。具体可用[第 79 份第 5 节](./79-curve-coniveau.zh.md)的有限 CW 紧像搬运。所有剩余 $h^a,\eta_a$ 都是完整的单值整类，故中心的 $a_j$ 原样保留。拉到 $X\times\mathbb P^j$ 并沿 $\mathbb P^j$ 积分恰给 $a_j$。先拉回不损失支撑余维，积分再至多损失 $j$。

这里补充任意系数时的拉回理由。对光滑射影簇间的态射 $f:Z\to Z'$ 和给定支撑 $B\subset Z'$，把图在 $Z\times Z'$ 内按 Chow 移动引理换成与 $Z\times B$ 合适相交的整循环。图拉回由其整基本类与原有 $A$ 系数类相乘后投影给出，换成有理等价的图不改这个算子。带支撑杯积及适当推前使结果支撑于交的投影，余维至少为原来的支撑余维。故不必假定中心的每个支撑都与预选线性空间横截。

## 2　中间交叉坐标的整数结论

记 $\mathcal A^p,\mathcal Z^p$ 如[第 80 份](./80-curve-integral.zh.md)。取 $k=2p,r=p$，$m>0$。此时 $N^pH^{2p-m}(X,\mathbb Z)=0$，因支撑对偶的维数界。因此每个代数循环在 $b$ 上的坐标为零，包含一切挠坐标。低次的 $a_j$ 恰取 $\mathcal A^{p-j}(X)$，高次至多取这个群，至少可独立取其 $d$ 倍。这是全整数结论。

有理霍奇类的中间交叉坐标也为零。由[第 80 份的霍奇轨迹论证](./80-curve-integral.zh.md)，若有非零坐标，会给消失上同调的非零有限单值轨道。其张成若为全空间则全单值群有限。这里消失部分的绝对不可约性来自消失球共轭、张成、交型非退化及 Picard–Lefschetz 公式。奇 $m$ 时剪切给无限单值。偶 $m$ 时交型不定，有限群平均又给正定型，与绝对不可约的唯一不变型矛盾。交型不定可直接在 Fermat 纤维检查。由 [Griffiths 留数公式](https://www.math.purdue.edu/~arapura/preprints/book-chap17.pdf#page=12)，本原 $(m,0)$、$(m-1,1)$ 的维数是 $(1+x+\cdots+x^{d-2})^{m+2}$ 在次数 $d-m-2$ 和 $2d-m-2$ 的系数，均非零。Hodge–Riemann 关系在这两型给相反符号。另见 [Peters 对超曲面单值的讨论](https://www-fourier.univ-grenoble-alpes.fr/~peters/Articles/PubSteen2.pdf#page=5)。

因此整中间交叉坐标恰好由 $H^{2p-m}(X,\mathbb Z)_{\rm tors}\otimes T$ 给出。在 $\mathcal Z^p(X\times Y)$ 内它是抽象直和因子，其投影可规范写成
$$
          \operatorname{Hom}\big(W,H^{2p-m}(X,\mathbb Z)_{\rm tors}\big).
$$
存在分裂由选择 $T$ 给出，不要求该选择在单值下不变。即使 $m$ 偶且 $d$ 在系数中不可逆也成立。

## 3　有理部分与余下高次

有理数上 $d$ 可逆，故 (1) 的所有坐标同时可达，且中次 $b$ 可用有理正交补表示。特别全部有理霍奇猜想在 $X$ 上成立当且仅当在 $X\times Y$ 上成立。并未消除 $X$ 上原有缺口。对于整数，只有 $m/2<j<m$ 还可能出现额外问题。$m=2$ 时没有此区间，故全部整式都能确定，见[下一份](./86-surface-all.zh.md)。
