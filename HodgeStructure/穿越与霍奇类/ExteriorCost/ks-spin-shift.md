# 一次式移位、二列图与 Clifford 平均给出的曲线来源界

接同组 K3 第 102–107 份。本份的移位及平衡思路在两线独立计算中交会。直接保留未补全的移位图，允许两侧秩不同，再用十九个生成元的谱而不逐词累计误差。

**结论。** 在极一般二次极化 K3 的 Kuga–Satake 一次结构到任一光滑射影连通曲线 $C$ 的一次结构的有理霍奇箭头中，若 $C\to\mathbb P^1$ 是任意有限 Galois 覆盖，则其复像在任何维数至多 $28$ 的不可约群表示上的投影为零。不要求表示自对偶或正交。因此与该 Kuga–Satake 簇任意幂的子阿贝尔簇同源的阿贝尔簇 $A$ 中，每条不可约曲线的正规化的 gonality 至少为 $30$。对 $n\le29$，$\operatorname{Sym}^n A$ 没有有理曲线。

以下前三节完全是有限维线性代数及射影直线上的向量丛，末节接回曲线。全篇均为手证。

## 一　对一个二列子空间作平衡

取 $V=\mathbb C^N$，赋标准 Hermite 内积。在 $V\otimes\mathbb C^2=V\oplus V$ 中取 $m$ 维复子空间 $M$，$P_M$ 为正交投影。若对每条复直线 $L\subset\mathbb C^2$ 有
$$
                    \dim(M\cap(V\otimes L))\le m/2,                    \tag{1}
$$
则可取一列 $g_j\in\operatorname{SL}_2(\mathbb C)$ 使
$$
           \operatorname{tr}_{V}(P_{g_jM})\longrightarrow (m/2) I_2 .
$$
这里 $\operatorname{tr}_V$ 是对每个 $N$ 阶分块逐块取迹，$g_j$ 只作用在两列指标上。

若某条 $L$ 取等，让两列分别沿 $L,L^\perp$，以 $\operatorname{diag}(t^{-1},t)$ 作用，$t\to+\infty$。一组适配交空间的基显示极限为落在第一列的交空间和第二列的投影像的直和，各维 $m/2$，成立。

若全都严格，固定 $M$ 的一枚单位外积体积元 $w$，在 $\operatorname{SL}_2(\mathbb C)$ 上极小化
$$
                   \|(\bigwedge^m (I\otimes g)) w\|^2 .
$$
将 $g$ 写作两个酉因子中夹 $\operatorname{diag}(t,t^{-1})$，$t\ge1$。对任一右酉因子，旋转后第一列的投影秩严格大于 $m/2$。因此旋转后外积中，取自第一列的向量数严格多于 $m/2$ 的各分量不会同时为零。由酉群紧致性，这些分量的平方和有一致正下界。故 $t$ 趋于无穷时上式一致趋于无穷，极小值存在。在极小点左乘 $\exp(sH)$，$H$ 任取无迹 Hermite 二阶矩阵。范数平方的对数在 $s=0$ 的导数为
$$
              2\operatorname{tr}\big((I\otimes H)P_{gM}\big) .
$$
用 $gM$ 的正交单位基计算 Gram 行列式即得。所有这样的导数为零，偏迹便为所需标量。

## 二　十九份同时正交的代价

现在 $N=512$。取复 Clifford 作用 $\gamma_i\ (1\le i\le19)$，满足 $\gamma_i^2=I$，互异者反交换。可选内积使它们全为酉的 Hermite 矩阵，因为由这些矩阵生成的群只含带号单项式，有限。在 $V\otimes\mathbb C^2$ 上令 $\Gamma_i=\gamma_i\otimes I_2$。

设 $M,R$ 为两份子空间，维数 $m=N-e,\ s=N-f$，且
$$
                    \Gamma_i M\perp R\qquad(1\le i\le19).              \tag{2}
$$
若 $M$ 满足 (1)，必有
$$
                  19^2 (N-e)(N-f)\ \le\ 17^2 (N+e)(N+f).              \tag{3}
$$

确实，更换 $M\to gM,\ R\to (g^*)^{-1}R$ 保持 (2)，其中 $g$ 只动两列。用第一节再取 Grassmann 簇中的收敛子列，可直接假设 $\operatorname{tr}_V P_M=(m/2)I_2$。对 $R$ 不需同时平衡。

在全部矩阵上取 Hilbert–Schmidt 内积，定义
$$
          \mathcal L(X)=\frac1{19}\sum_i \Gamma_i X\Gamma_i .
$$
在 $\operatorname{tr}_V X=0$ 的子空间上，$\mathcal L$ 的范数为 $17/19$。逐项核对。令 $I$ 为 $\{1,\ldots,19\}$ 大小 $k\le9$ 的子集，$\gamma_I$ 为升序乘积。除空乘积外这些矩阵都无迹，因为可找到一枚生成元与之反交换。两枚不等的乘积间的内积也为零，因为相消后是非空且长度不超过十八的单项式，同样有反交换的生成元。总数为 $2^{18}=N^2$，故正交张满。对任意二阶矩阵 $D$，
$$
          \mathcal L(\gamma_I\otimes D)
                     =\frac{(-1)^k(19-2k)}{19}\,\gamma_I\otimes D .
$$
用 $1\le k\le9$ 即得范数。

令 $P=P_M-(m/(2N))I$ 及 $H=P_R-(s/(2N))I$。由 (2)、平衡与 Cauchy 不等式，
$$
    \frac{ms}{2N}
         =-\langle\mathcal L(P),H\rangle
         \le \frac{17}{19}
             \sqrt{\left(m-\frac{m^2}{2N}\right)\left(s-\frac{s^2}{2N}\right)} .
$$
两边平方即得 (3)，零维情形本来就成立。故若 $e,f\le d$ 且 $d\le28$，则 (1) 必失败，因为 (3) 要求 $19(512-d)\le17(512+d)$，即 $18d\ge512$。

## 三　如果移位图处处不平衡，就会有负次数线丛的非零截面

沿用第 104 份的抽象输入。设 $E,F$ 为射影直线上的向量丛。十九份泛函 $\lambda_i$ 作用在 $H^0(E\otimes F)$，由乘法诱导十九份双线性配对。假设左右截面空间中各有一个同时的 $N$ 维直和块 $S,T$，与对侧补没有交叉项。经过固定的可逆认同，第一块配对为
$$
                H_i(u,v)=v^{\mathsf t}\gamma_i u
                                  \qquad (u\in S,\ v\in T).
$$
把 $E,F$ 换成 $S,T$ 各自生成的像层，仍将原配对限制在新的截面上。第一块与直和分解仍存在，秩只会降低。令此时秩分别为 $e,f$，记两份第一块投影为 $\pi_S,\pi_T$。

在射影直线的点 $x$ 取非零一次式 $\ell_x$ 消于 $x$。记
$$
  U_x=\ker(S\to E_x),\qquad U'_x=\ker(T\to F_x).
$$
因整份生成，维数为 $m=N-e,\ s=N-f$。固定一次式 $\ell$，对 $u\in U_x,\ v\in U'_x$ 取
$$
     X_x(u)=\pi_S\big(\ell u/\ell_x\big),\qquad
     Y_x(v)=\pi_T\big(\ell v/\ell_x\big).
$$
在分母处原截面消失，故括号里都是全局正则截面。张量积上的恒等式
$$
                    (\ell u/\ell_x)\otimes v=u\otimes(\ell v/\ell_x)
$$
及没有交叉项这一点一起给出
$$
                     v^{\mathsf t}\gamma_i X_x(u)
                            =(Y_x(v))^{\mathsf t}\gamma_i u .
$$

取
$$
 M_x=\{(u,X_x(u)):u\in U_x\},\qquad
 R_x=\{(-\overline{Y_x(v)},\bar v):v\in U'_x\}.
$$
这就是 (2)。因此若 $e,f\le28$，则对每个 $x$，图 $M_x$ 有一份与 $V\otimes L$ 的交维数严格超过一半。图与纯第二列交为零，所以 $L$ 只能由 $(1,c_x)$ 张成。即
$$
                \dim\{u\in U_x:X_x(u)=c_x u\}>m/2 .                    \tag{4}
$$
这样的 $c_x$ 唯一，因为不同特征值的两份子空间交为零。

这里须计入 $\ell_x$ 的标架变化。令 $D_x$ 为消于 $x$ 的一次式直线，$D$ 是 $H^0(\mathcal O(1))\otimes\mathcal O\to\mathcal O(1)$ 的核，故 $D\simeq\mathcal O(-1)$。移位真正给出一份代数丛映射
$$
       \widetilde X:\mathcal U\longrightarrow S\otimes D,\qquad
           u\longmapsto X_x(u)\otimes\ell_x.
$$
确切地，$D\otimes H^0(E(-1))$ 在 $H^0(E)\otimes\mathcal O$ 中按乘法逐点单射，像是全部求值核。先将 $\mathcal U$ 嵌入其中，再在第二个因子上乘 $\ell$ 并投影即可。这里 $\mathcal U$ 的纤维为 $U_x$。

用 $\iota:\mathcal U\hookrightarrow S\otimes\mathcal O$ 记包含。在以直线为点的射影丛 $\mathbb P(\mathcal O\oplus D)$ 内，对坐标 $[t:\xi]$ 要求
$$
                       \operatorname{rk}(t\widetilde X-\iota\otimes\xi)<m/2 .
$$
这是由子式给出的闭条件，$t=0$ 处没有解，且 (4) 给出每条纤维唯一的点。在约化后取支配底的一份不可约分量，对底有限且因特征零为一次，底正规，故为同构。于是 $\xi/t$ 是 $D$ 的全局截面，必须为零。然而选非零 $\ell$，在其零点 $x$ 取 $\ell_x=\ell$，此时 $X_x$ 恰为包含，必有 $c_x=1$，矛盾。

## 四　回到任意次数的有限覆盖

用[有限特征的铺开](./ks-abelian-base.md)及同组第 104 份第四节。若给定维数 $d$ 的复群表示确有非零旋量投影，对该表示及其对偶取重数丛，初始秩为 $d$。从重数的非退化配对选择两份旋量副本，便是第三节的同时直和块。维数 $d\le28$ 不可能。

若曲线正规化到直线有次数 $n\le29$ 的非常值映射，取 Galois 闭包，曲线一次群拉回后只用 $n$ 点置换表示中的成分。平凡部分因商是射影直线而为零，每个其余成分维数至多 $n-1\le28$。所以从指定的 Kuga–Satake 一次群到曲线一次群没有非零有理霍奇映射。这排除曲线到 $A$ 的任何非常值态射。将无序 $n$ 点的一参数有理族拆成函数域上的各支闭点，同样得到次数不超过 $n$ 的曲线覆盖上的映射，故原族也只能恒定。

本结论控制可产生旋量的实际曲线及其商。没有藉此构造出到 K3 的代数对应，也没有由此解决一般有理霍奇猜想。
