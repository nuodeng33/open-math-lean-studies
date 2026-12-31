# 一条双有限对应的矩、实际链与有理 Chow 投影

这是对主线提出的 Hankel 构造的一轮独立审查。以下确认其数学主张，并给出固定任意有限读数长度时的链空间、闭路与投影加强。所有几何论证为手证。末节说明哪些部分有已有来源，尚不据此声称文献优先权。

## 1　数值上界和一套精确的 Chow 代表

令 $X$ 为光滑连通复射影簇，$n=\dim X>0$。取很丰沛类 $L$，$d=\int_X L^n$。记
$$
 b_p=\dim_{\mathbb Q}N^p(X)_{\mathbb Q},\qquad
 b=\sum_{p=0}^n b_p,\qquad H=L_1+L_2 .
$$
数值等价按所有互补余维循环的配对定义，不使用数值等价与同调等价一致。每个 $b_p\ge1$，因 $L^p$ 的度为 $d$。数值配对完美，维数有限，且 $b_p=b_{n-p}$。

对任一代数自对应 $\Gamma$，使用第一槽拉回第二槽推前的作用。置 $\Gamma^{\circ0}=\Delta_X$，
$$
 \mu_j=\sum_{p=0}^n\int_{X^2}[\Gamma^{\circ j}]L_1^p L_2^{n-p},
 \qquad H_q=(\mu_{i+j})_{0\le i,j<q}.
$$
把各 $L^p$ 并成一列 $v$，把各度数泛函并成一行 $\ell$，把数值作用并为 $A$。则 $\mu_j=\ell A^j v$。故任何 $\Gamma$ 的 $\operatorname{rank}H_q\le\min(q,b)$，不需要额外正性。

对每个 $p$，在 $N^p$ 中把 $L^p/b_p$ 加上度数零超平面的一组基及其负和，得 $b_p$ 枚等度数基。把度数零的基先提升到有理 Chow 群再取负和，因此可直接在 Chow 群中安排
$$
      \sum_i u_{pi}=L^p,\qquad
      \int_X u_{pi}L^{n-p}=d/b_p .
$$
取互补次数的对偶循环 $w_{pi}$，使 $\int_X w_{pi}u_{pj}=\delta_{ij}$。在数值群上 $\sum_i w_{pi}=(b_p/d)L^{n-p}$，故可以把差集中补到一个 $w_{pi}$，不改变对偶条件，并得到**有理 Chow 群中的等式**
$$
                            \sum_i w_{pi}=(b_p/d)L^{n-p}.          \tag{1}
$$
不要求 $w_{pi}$ 与事先所取的 $u_{n-p,j}$ 在有理等价下线性相关。

因此
$$
  \iota:\prod_p {\rm Mat}_{b_p}(\mathbb Q)\longrightarrow
          {\rm CH}^n(X\times X)_{\mathbb Q},\qquad
  E_{ji}^{(p)}\longmapsto w_{pi}\boxtimes u_{pj}                   \tag{2}
$$
是乘法单射。复合时中间两项的积分给 Kronecker 符号，异次复合因推到点后次数不对而为零。单射由在 $u_{pi}$ 上的作用可见。其单位像为 $P=\sum w_{pi}\boxtimes u_{pi}$，并不预设 $P=\Delta_X$。选择跨全部 $p,i$ 正有理互异的 $\lambda_{pi}$，令 $T=\sum\lambda_{pi}w_{pi}\boxtimes u_{pi}$。由 (1) 得
$$
      cT+tH^n=\iota\left(\bigoplus_p A_p(t)\right),\qquad
      A_p(t)=c\,\operatorname{diag}(\lambda_{pi})
               +t\binom np\frac d{b_p}\mathbf1\mathbf1^\top .      \tag{3}
$$
此式在有理 Chow 群成立。每块对称正定，且
$$
   \mu_j=\sum_p(d/b_p)\mathbf1^\top A_p(t)^j\mathbf1.
$$
$j=0$ 时须用对角作几何单位，数值公式仍给 $(n+1)d$。以各块 $\sqrt{d/b_p}\,\mathbf1$ 组成向量 $z$，则 $H_q$ 是 $z,Az,\ldots,A^{q-1}z$ 的 Gram 矩阵。$t=0$ 的 $H_b$ 为非零权平方 Vandermonde 行列式，故对固定的 $c>0$，只有有限多个 $t$ 能使它奇异。避开后所有 $q$ 同时达到上界，全部不超过 $b$ 阶的前导主块正定。特别 $A$ 在实数上有 $b$ 枚两两不同的正特征值，否则一个向量不可能循环张满。

## 2　几何实现与双有限性

固定正整数 $N$ 清 $T$ 的分母，把 $(-1)^{n-1}NT$ 的循环代表逐项换成带系数的结构层，在 $K_0(X^2)$ 得秩零类 $\beta$。有理 Chow 群中 $\operatorname{ch}_j\beta=0$ 对 $j<n$，$\operatorname{ch}_n\beta=(-1)^{n-1}NT$。写 $\beta=[E^+]-[E^-]$，用 $\mathcal O(-aH)^{\oplus r}\twoheadrightarrow E^-$ 的核与 $E^+$ 直和，再扭以 $aH$ 得固定秩 $r\ge n$ 的向量丛 $F$。对大整数 $k$ 令 $F_k=F(kH)$。则
$$
   c_n(F_k)=(n-1)!\,N T+\binom rn k^n H^n .
$$
这里 $c=(n-1)!\,N$ 与 $k$ 无关。选择 $k$ 充分大即可避开第 1 节的有限例外。

取 $r-n+1$ 个一般截面，记参数空间为 $\mathbb A^M$，用 $\Gamma$ 表示它们相关的退化簇。一次掉秩的余维为 $n$，二次掉秩的余维 $2(n+1)>2n$，故一般截面处处至多掉一秩且退化簇光滑。也可在 $X^2\times\mathbb P^{r-n}$ 上记录唯一的核线，得到 $F_k\boxtimes\mathcal O(1)$ 的零点簇，推前得 $c_n(F_k)$。非空性由交数，连通性由[下页第 3 节](./11-paths.zh.md)的 $j=1$ 情形。光滑连通即不可约。

两投影都必须单独检查。对任一投影，取同一纤维内 $n+1$ 个有序互异点，总配置维数为 $n+n(n+1)$。在各点上截面值可以任意给定，所以同时掉秩的关联维数至多 $M+n$。若某参数有正维纤维，固定该纤维即可得到维数至少 $n+1$ 的互异点配置。故有此现象的参数像维数至多 $M-1$。这一步只用有限型可构造分层，不需要把互异点配置空间说成适当。两侧都避开后，投影适当拟有限，所以有限。由同维、不可约而满。光滑源 Cohen–Macaulay，光滑目标正则，[奇迹平坦性](https://stacks.math.columbia.edu/tag/00R4)给平坦。这里也可直接用正则局部环上的极大 Cohen–Macaulay 模自由性。

以上任意固定数目点上的值和一阶喷射能统一独立指定。因 $F(a'H)$ 可取整体生成，$H$ 很丰沛，对 $e$ 个互异点，要在某一点保留一阶喷射而在其余点为二阶零，可先乘其余 $e-1$ 个分离线性式的平方，最后再乘一份线性式调节该点喷射。所需扭转只依固定长度上界，无需逐点改 $k$。

## 3　在有理 Chow 环中恢复投影

令 $\chi(z)=z^b+\sum_{j=0}^{b-1}c_jz^j$ 为 $A$ 的特征多项式，$c_0\ne0$。只从 $\mu_0,\ldots,\mu_{2b-1}$ 解
$$
         H_b(c_0,\ldots,c_{b-1})^\top
                            =-(\mu_b,\ldots,\mu_{2b-1})^\top
$$
即可确定它。存在性由 Cayley–Hamilton，唯一性由前导块可逆。因为 (2) 保乘而单位像为 $P$，不必假定全部对应环的任何幂零性，就有
$$
    P=-\frac1{c_0}
        \left(\Gamma^{\circ b}+\sum_{j=1}^{b-1} c_j\Gamma^{\circ j}\right)
       \quad\text{于 }{\rm CH}^n(X^2)_{\mathbb Q}.                 \tag{4}
$$
每个次数块的特征多项式互素，所以用 $\mathbb Q[z]$ 中国剩余定理，规定在第 $p$ 块上取 $1$、其他块取 $0$，再规定 $z=0$ 时取 $0$，即可得到各 $P_p$ 都是无常数项的 $\Gamma$ 多项式。每个块的特征多项式也可分别从分次数矩读取。这里恢复的是所选数值基的 Tate 直和项，在 $P$ 的补中仍可能有待判定的方向。

每次都有
$$
      b_p\le\dim_{\mathbb Q}\operatorname{cl}({\rm CH}^p_{\mathbb Q})
            \le\dim_{\mathbb Q}\operatorname{Hdg}^{p}(X).
$$
全余维霍奇猜想成立时，霍奇子空间与互补次数的霍奇子空间配对完美，因而第一不等式也取等。可用 Lefschetz 分解及本原块的 Hodge–Riemann 关系证明该完美性。反向总和取等强迫各次都取等。故在所有光滑不可约双有限平坦对应中，存在一个前导块达到霍奇维数总和，恰好等价于完整有理霍奇猜想。对上述已构造的特定对应，这又等价于 $P$ 在所有有理霍奇类上恒等。构造本身使用数值基，没有由已知极化单独算出未知的 $b$。

## 4　先行资料

* [Kleiman 1969 年原文第 5 节](https://www.numdam.org/article/PMIHES_1969__36__281_0.pdf#page=17)的 Grassmann 退化与平滑方法已有中维有理循环可用光滑代表线性生成的依据。[Kollár–Voisin 的主整数结论](https://arxiv.org/pdf/2311.04714#page=2)针对严格低于中维的范围。本页的清分母与丰沛扰动不构成新的整平滑定理。
* [Fulton《Intersection Theory》](https://doi.org/10.1007/978-1-4612-1700-8) 中的退化公式、支撑余维处的首项 Chern 特征和对应复合给出第 2 节的基本工具。第 177 份已用过同类高扭转与核线技术。
* [Truong 的动力对应研究目录](https://www.mn.uio.no/math/english/people/aca/tuyentt/)涉及对应对数值群与上同调的迭代作用及谱半径比较。这里使用整条有限矩序列，未用动力次数比较来推出标准猜想。
* 检索了循环平滑、双有限对应、数值群、Hankel 序列、闭路与迭代次数的组合。未定位到同时给出“一个光滑不可约双有限平坦对应、所有前导矩最大秩、任意指定有限长度的无重闭路及 Chow 投影恢复”这一组完整量词的文献。未对优先权作结论。
