# 只用正项外幂，在每一奇数秩旗的顶次留下非零读数

仍用主册 1307 及[两条弧](./quadric-arcs.md)，$a=n-1\ge3$ 为奇数，$d=a-1$。允许把秩从主册 1309 的 $2a$ 改为另一个**只依赖 $a$ 的固定值**，先取 $[w]=[c\,db_1\wedge\cdots\wedge db_d]$。指定一条光滑平面二次曲线 $C\subset D$。

**结论。** 存在有限的 $R_a$ 和 $B_a$，与域、系数、$m$ 无关，使每一层 $m\ge n$ 上均有实际丛 $F$ 满足
$$
 \operatorname{rk}F=R_a,\quad [F|_{D_K}]=R_a[\mathcal O],\quad
           P_{m,k'}(F)=[w],\quad b(F)\le B_a\sqrt m.                  \tag{1}
$$
因此中间次数的任一泛点输入都适用。有限和取直接和即可，相应秩和界乘项数。对任意 $\dim X\ge d$ 可用 $\binom{\dim X}d$ 项。本文没有证明 $R_a$ 能取成 $2a$。[四维的单项](./quadric-square.md)可单独保留原秩。

## 一　用正整数次数同时消去不同阶

对 $0<q<1$ 定义普通伯努利分布的累积量
$$
       \log(1-q+qe^x)=\sum_{j\ge1}\kappa_j(q)\frac{x^j}{j!}.
$$
直接微分得 $\kappa_1=q,\ \kappa_{j+1}=q(1-q)\kappa_j'(q)$。故 $j\ge2$ 时 $\kappa_j$ 在两端为零，且为次数恰 $j$ 的有理系数多项式。

可以选有限多个 $q_i\in\mathbb Q\cap(0,1)$ 和正整数 $v_i$，使
$$
        K_j=\sum_i v_i\kappa_j(q_i),\qquad
        K_2>0,\quad K_3=\cdots=K_{a-1}=0,\quad K_a\ne0.               \tag{2}
$$
确实，令 $w_j=\kappa_j/(q(1-q))$。$j=3,\ldots,a$ 的 $w_j$ 各有不同的正次数，且积分 $\int_0^1w_j(q)\,dq=0$。它们的任何非零实线性组合都非常数，必有正负值。于是有理点 $q$ 给出的向量 $(w_3(q),\ldots,w_a(q))$ 中有限多枚的凸包以零为内点。具体地，每个单位线性泛函都在某个有理点取负，单位球面紧致给出有限子覆盖，分离定理即得内点。取充分小的正有理 $\delta$，将 $(0,\ldots,0,\delta)$ 表为这些向量的有理凸组合。可在包含该点的一张仿射独立单形中解有理方程。删零权，再将各权除以 $q_i(1-q_i)$ 并统一清分母，即得 (2)，包括 $a=3$ 的空消去情形。

## 二　一份实际丛运算

写 $q_i=A_i/(A_i+B_i)$，$A_i,B_i$ 为正整数。对秩 $u$ 的丛 $E$ 定义
$$
 \Phi(E)=\bigotimes_i
       \left(\bigoplus_{h=0}^{u}(\bigwedge^h E)^{
                         \oplus A_i^hB_i^{u-h}}\right)^{\otimes v_i}.
$$
记 $r_u=\operatorname{rk}\Phi(E)=\prod_i(A_i+B_i)^{uv_i}$。在通常有理 Chow 群或负循环陈特征中，只取重量不超过 $a$，有
$$
           \log\frac{\mathrm{ch}(\Phi(E))}{r_u}
                     =\sum_{j=1}^a K_j\,\mathrm{ch}_j(E).              \tag{3}
$$
对 Chow 群这是对每个陈根写第一节生成式。负循环里用有理 Newton 恒等式
$$
 \log\!\left(\sum_h z^h [\bigwedge^h E]\right)
               =\sum_{l\ge1}(-1)^{l-1} z^l\psi^l[E]/l,
$$
以及 [Cortiñas–Haesemeyer–Weibel 推论 7.2](https://arxiv.org/pdf/math/0703133#page=16)，即 $\mathrm{ch}_j(\psi^l E)=l^j\mathrm{ch}_j(E)$。这里只需对陈特征的**正次**部分取对数，先除掉秩多项式 $(1+z)^u$，定重后为有理函数恒等式，故可代入 $z=A_i/B_i$。这也避开将实数幂级数代入 $z\ge1$ 的问题。有限型以外的域可先在光滑有限生成模型上取所有丛和变换，再换域。

## 三　正次补偿只需平方根扭

取[线性上界](./quadric-linear.md)第 2 节的 $E=E_{a,c'}$ 和相应零弧 $E_0=E_{a,0}$。坐标可经常数域等距变换，保证 $C$ 不包含于最后一级变换的超平面 $H$。这一步仅依赖 $b_i,C$，见[四维情形](./quadric-square.md)。系数 $c'$ 最后选。两份丛取完全相同的秩与扭数。置 $u=u_a,\ v=u_{a-1},\ w_0=u_{a-2}$，$h=c_1(\mathcal O_D(1))$，$t_{a-1}=T$。可以将最后的 $T$ 提高到
$$
                  T=l^2+2,\qquad l=\lceil\sqrt{t_{a-1}^{\rm old}}\rceil.
$$
$u,v,w_0$ 都只依赖 $a$，$l=O_a(\sqrt m)$。两丛限制到 $D_K$ 后的陈特征相同，且
$$
                \mathrm{ch}_2(E|_D)=(-vT+w_0+v/2)h^2.                 \tag{4}
$$
确实上一层一次项是 $-w_0 h$，最后一级按 Cartier 除子推前乘上 $1-e^{-h}$ 并取负。

取数列 $s_\nu$，由 $2v$ 枚 $l$ 和 $3v-2w_0$ 枚一组成。因此
$$
            \sum_\nu s_\nu^2=2vT-2w_0-v.
$$
对每个 $s$ 写 $L_s=\mathcal O(s)$。取如下实际丛
$$
        F=\Phi(E)\otimes\Phi(E_0)^\vee\otimes
              \bigotimes_\nu\big(\Phi(L_{s_\nu})\otimes
                                          \Phi(L_{s_\nu})^\vee\big).
                                                                    \tag{5}
$$
秩 $R_a=r_u^2 r_1^{2(5v-2w_0)}$ 确只依赖 $a$。在 $D$ 上用 (3)。奇数阶因对偶两两消去，偶数高阶因 (2) 为零，二次由 (4) 和平方和精确抵消。故 $\mathrm{ch}(F|_D)=R_a$。分裂奇维二次超曲面的整 $K_0$ 无挠，每个维数各一个胞腔，闭包结构层由不同首个非零陈次给有理线性独立，故约化整类也是秩。

## 四　顶次读数仍保留

令 $F_0$ 由 (5) 中的 $E$ 改为 $E_0$。其整类在反射下不变，因为零弧及全部旗均保持不变，每一步初等变换的类只依赖前一层的类。故 $P_{m,k'}(F_0)=0$。由线性上界第 2 节式 (4) 及[支撑计算](./quadric-arcs.md)，$E-E_0$ 的负循环陈特征只可能有第 $a$ 重量。于是 (3) 应用于 (5) 和 $F_0$ 后得
$$
               \mathrm{ch}_a(F)-\mathrm{ch}_a(F_0)
                   =R_a K_a\,\mathrm{ch}_a(E-E_0).
$$
由于 $R_a K_a$ 为非零有理数，取 $c'=c/(\lambda R_a K_a)$ 并用两弧公式，就得到 (1) 的读数。这里用到了 $a$ 的奇性。若把 $E_0^\vee$ 直接改为 $E^\vee$，这一读数也会被消去。

在 $C$ 上，两丛 $E,E_0$ 均嵌入平凡丛，因为 $C$ 不含于 $H$。故一切分裂次数非正且总和 $-2v$，每个分裂次数的绝对值都不超过 $2v$。再作 (5)，秩与运算次数都固定，只引入固定多条扭数为 $O_a(\sqrt m)$ 的线丛，得到 $b(F)=O_a(\sqrt m)$。这完成 (1)。

本页通过正整数次的张量积和外幂同时控制许多陈数，代价是秩可能很大。按主册 1309 的相同证明，在这里规定的这一固定秩下，非零读数仍有四次方根下界。尚不能把平方根上界当作环境上代数实现。
