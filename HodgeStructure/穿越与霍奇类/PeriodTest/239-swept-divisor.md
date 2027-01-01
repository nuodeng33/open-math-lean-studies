# 239　用一份扫过全簇的除子族强迫新的几何支撑

工作手证，待独立复核。以下取有理系数。引入的检验只需要一般成员解消上的一个奇次 Betti 数。它不先要求某条法函数在给定位置为零，不要求选择有理提升、标准退化或低维代数循环。

令 $X$ 光滑连通复射影，$\dim X=2p\ge2$，$m=2p-1$。$B$ 为光滑连通复射影簇，$\dim B=a>0$，$Y\subset X\times B$ 为有效 Cartier 除子，每个纤维均为真除子，允许奇异、非约化或不连通。记 $f:Y\to B,\ g:Y\to X$。先要求
$$
       [Y]=h\boxtimes1+1\boxtimes l,\quad
                  h\ \text{丰沛},\quad \int_B l^a\ne0.                  \tag{1}
$$
例如从任意丰沛束的线性系中取正维射影子簇再解消。$l$ 即参数超平面类的拉回。

一般闭点 $b$ 上，在 $H^m(Y_b)$ 上用该纤维的带重数基本循环作交替配对。令 $r$ 为这个配对的秩减去 $b_m(X)$。配对可在一个稠密开部上作为局部系统的配对来算。总有
$$
     0\le r\le \sum_i b_m(\widetilde Y_{b,i})-b_m(X),                  \tag{2}
$$
其中 $\widetilde Y_{b,i}$ 为各约化不可约分量的任意光滑射影解消。若一般纤维光滑，$r$ 就是通常的消失部分维数。

**结论。** 如果 $r<2a$，则
$$
\begin{aligned}
   \bigcap_{b\in B(\mathbb C)}\ker[H^{2p}(X)\to H^{2p}(Y_b)]&=0,\\
      H^{2p}(X)&=\sum_{b,i}
                   (g_{b,i})_*H^{2p-2}(\widetilde Y_{b,i})(-1).
\end{aligned}                                                        \tag{3}
$$
$g_{b,i}$ 是解消到原簇的映射。第二行至多选 $b_{2p}(X)$ 份来源就够。特别每个有理霍奇类都是下一级有理霍奇类的实际推前和。$p=2$ 时这就给该类的代数性，因来源只需除子。所有 $p$ 都给出几何余级至少一，不仅对有理霍奇子空间成立。

## 一　支撑类定义一份能在每个特殊纤维上用的迹

记 $\iota:Y\hookrightarrow X\times B$。包络线丛的典范截面在 $Y$ 外非零，给一个带支撑的第一陈类
$$
           u\in H^2_Y(X\times B).
$$
它沿任意纤维限制为相应截面的带支撑第一陈类，等价于带各泛点重数的除子基本类。具体可从线丛零截面的相对 Thom 类拉回，在约化支撑每个一般光滑点用一枚法向圆盘求度数。余下较小的闭子集实余维至少四，不能改变二次带支撑类。这也说明全程不必给 $Y$ 假设光滑性。

在有理拓扑层的导出范畴内，以上有支撑类由伴随给出
$$
  \iota_*\mathbb Q_Y\longrightarrow\mathbb Q_{X\times B}[2],
  \qquad
  A=Rf_*\mathbb Q_Y\longrightarrow\mathbb Q_B[-2m].                   \tag{4}
$$
第二箭头为沿 $X$ 投影作适当直像再取 $H^{4p}(X)$ 的积分。第一箭头作用在来自 $X\times B$ 的普通类上，先限制后推回就等于杯积 $[Y]$，因为与普通限制态射的复合正是忘支撑后的 $u$。这是用支撑类的定义，不使用奇异纤维的完美对偶。

按适当基变换，$A$ 仅在 $[0,2m]$ 有上同调层。于是 (4) 只读 $R^{2m}f_*\mathbb Q$，逐点就是沿带重数除子的积分。取
$$
    R=R^m f_*\mathbb Q,\qquad
    Q:R\otimes R\to R^{2m}f_*\mathbb Q\longrightarrow\mathbb Q_B .
$$
它是可构造层间的反对称配对。拉回的常值层 $V=\underline{H^m(X)}$ 上的配对为 $\int_X\beta\gamma h$，由硬 Lefschetz 完美。故 $R=V\oplus R'$，其中 $R'$ 为与 $V$ 正交的层。另一方面每个纤维的带重数积分可先拉至各分量解消再积分加总。即得 (2)。

## 二　无需缩小底的第一次 Leray 读数

暂有 $\alpha\in H^{m+1}(X)$ 在每个 $Y_b$ 上为零。则 $g^*\alpha$ 在 $H^{m+1}(B,A)$ 中提升到一枚
$$
             z_\alpha\in H^{m+1}(B,\tau_{\le m}A).
$$
确实 $\tau_{>m}A$ 这一次数的超上同调就是 $H^0(B,R^{m+1}f_*\mathbb Q)$，由各点限制检验。提升唯一，因为再低一次为零。记 $\theta_\alpha\in H^1(B,R)$ 为沿 $\tau_{\le m}A\to R[-m]$ 的像。

对每枚 $\beta\in H^m(X)$ 亦将 $g^*\beta$ 唯一提升到 $H^m(B,\tau_{\le m}A)$，读数就是 $V$ 中相应常截面。算两枚提升的杯积再取迹时，只须用它们的读数。这是因为
$$
    \tau_{\le m}A\otimes\tau_{\le m}A
            \xrightarrow{\ \cup\ } A\longrightarrow \mathbb Q_B[-2m]
$$
自然经过源的最高层 $(R\otimes R)[-2m]$，其上的箭头即 $Q$。这里在域上作层张量，逐茎无高阶 Tor。故由 (1)、(4)
$$
       Q(\theta_\alpha,\beta)
          =\pm(\operatorname{pr}_B)_*
                (\operatorname{pr}_X^*(\alpha\beta)\,[Y])=0 .
$$
首项次数比 $X$ 最高次数高一，次项低一。这对每枚 $\beta$ 成立，故 $\theta_\alpha$ 来自 $H^1(B,R')$。尤其无需假设 $H^1(B)=0$。

令 $\gamma$ 也在每份纤维上消失，同一计算给出
$$
      Q(\theta_\alpha,\theta_\gamma)
                =\pm\left(\int_X\alpha\gamma\right)l .                 \tag{5}
$$
符号只由两次平移 $[-m]$ 与底次数一相交产生，用任一统一约定都不影响下文。

## 三　只在一般点估秩，不能只在一般点作杯积

取稠密开集 $j:U\hookrightarrow B$，使 $R'|_U$ 为局部系统。令 $E$ 为其模去配对根基，秩为 $r$。在整个 $B$ 上取
$$
               W=\operatorname{im}\big(R'\to j_*E\big).
$$
配对 $Q$ 经 $W$ 下降。确实任一开集内，若其中一枚局部截面落在上述核中，配对是限制到稠密开部后为零的局部常数，必在整个开集为零。$W$ 可构造，特殊茎的维数是否超过 $r$ 无须判断。

取 $\gamma=\alpha$，把 $\theta_\alpha$ 在 $H^1(B,W)$ 的像记作 $t$。由分次交换性，有理系数的
$$
             t^{2a}\in H^{2a}(B,W^{\otimes 2a})
$$
对各因子置换仅差置换的符号。因而它来自 $H^{2a}(B,\bigwedge^{2a}W)$，可以用反对称平均。若 $r<2a$，这一外幂层在 $U$ 为零，只能支撑在维数至多 $a-1$ 的闭集上。按可构造层的实维上界，$H^{2a}(B,\bigwedge^{2a}W)=0$。也可将该闭集剖为有限个局部系统光滑层，逐一用紧支撑上同调的实维界。对 $t^{2a}$ 成对作 $Q$ 即得
$$
                        \left(\int_X\alpha^2\right)^a l^a=0 .
$$
所以所有同时消失的向量均各自零自交。这一步没有从开集上最高次类的非零性作推理，在缩小底之前就已作出全底上的截断和配对。

## 四　从零自交返回几何支撑

所有同时消失的向量形成有理子霍奇结构，因为限制映射为混合霍奇结构的态射，且有限维中交有限次即稳定。它们满足 $h\alpha=0$，由限制到任一纤维再推回得到。由 Hodge–Riemann 双线性关系，本原空间内的有理子霍奇结构上中间配对非退化。上节给它全为零，故子空间只能为零。

还需比较奇异纤维与解消的核。对任一射影簇 $D$ 及其各约化分量的光滑射影解消不交并 $\widetilde D\to D$，
$$
            \operatorname{Gr}^W_j H^j(D)\longrightarrow H^j(\widetilde D)
                 \quad\text{单射}.
$$
可用 [Deligne 的适当超解消](https://www.numdam.org/item/PMIHES_1974__44__5_0/)，或按 [14 第三节](./14-fixed-relative.md) 的适当满射最高权论证。当 $H^j(X)$ 的像在解消后为零时，原来已为零，因其来自纯重 $j$ 且态射严格。于是 (3) 第一行也可改用各解消上的拉回检测。其伴随为各解消到 $X$ 的同调推前。由 Poincaré 对偶给出第二行，取足以张满的一份有限子表。用纯可极化有理霍奇结构的半单性即可对有理霍奇类选出同型原像。

可对照 [Schnell 关于正规函数的两条观察](https://www.claymath.org/library/proceedings/cmip09c.pdf#page=84) 所用的沿曲线取回自交。在这里由一个奇次交替配对及底的最高杯积直接保证必有非零限制。对高次一般超平面族，$r$ 可能大大超过 $2a$，现阶段未能把这个充分条件用于每个 $X$。
