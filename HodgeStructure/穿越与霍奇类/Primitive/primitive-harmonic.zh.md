# 一枚明确的调和张量与一张全迷向图

接[有限维计数](./primitive-finite.zh.md)。本稿只依赖该稿的有限公式及[偏迹引理与双点摊开](./primitive-half.zh.md)，无须恢复代数群。沿用 $W=P^i(Y)=A\perp V$，$a=\dim A,\ v=\dim V>a,\ v\ge5$，$B_{<i}(X)$，截面很一般。若 $a=0$，低次已给 $B_i(X)$。下设 $a>0$。

## 1 把差分改成单个核

用 $W$ 的交型转为多线性形式，按极化统一符号，忽略对应的 Tate 扭。记
$$
 (b,n)=
 \begin{cases}
 (a,v)&i\text{ 偶},\\
 (a/2,v/2)&i\text{ 奇}.
 \end{cases}
$$
偶数情形把 $\mathcal R_t$ 定义为可分解 $t$ 次协向量的平方在 $\Lambda^t W^\vee\otimes\Lambda^t W^\vee$ 中的张成，乘法为两列中分别外乘，列与列之间没有交叉号。奇数情形取 $\mathcal R_t=\Lambda^{2t}W^\vee$，乘法为通常外乘。代数子空间维数是前稿的 $F(t)$。偶数情形可直接看交集等于投影像，因为行对称再列交错的 Young 算子平方是自身的非零有理倍数。也可对这个像使用两个正交投影相乘与其伴随之积的非零谱投影，它是无常数项有理多项式，故保持代数性。

把 $A,V$ 的交型零延拓记为 $g_A,g_V\in\mathcal R_1$，总交型为 $g=g_A+g_V$。前两份均为有理霍奇型，不预设其代数性。以 $G$ 记乘 $g$，以 $c$ 记相应收缩。偶数时在复正交单位基 $e_h$ 中
$$
  G=\sum_h (e_h^\vee\wedge -)\otimes(e_h^\vee\wedge -),\qquad
  c=\sum_h \iota_{e_h}\otimes\iota_{e_h}.
$$
内乘一枚可分解外形式仍可分解或为零，故两个算子都保持矩形片。奇数时取标准辛基 $(e_h,f_h)$，$g=\sum_h e_h^\vee\wedge f_h^\vee$，$c=\sum_h\iota_{f_h}\iota_{e_h}$。这同时规定了辛逆配对的符号。算子都由整个 $W$ 的配对、逆配对及置换给出，故保持有理代数部分及有理霍奇部分。

每个坐标或每对辛坐标对 $[c,G]$ 的贡献为一减去该坐标在两列中的总出现次数，或一减去一对辛坐标在该楔中的总出现次数。不同下标的算子相互交换。于是
$$
                [c,G]|_{\mathcal R_t}=(b+n-2t)I .
$$
这给出有限维 $\mathfrak{sl}_2$ 作用。在任一上述子空间内，$c:\mathcal R_b\to\mathcal R_{b-1}$ 满射，因为目标权 $n-b+2>0$，在各不可约串中都可由低两权升上来。故 $\ker c$ 的代数维数为 $F(b)-F(b-1)$，只可能是零或一，等于一恰在 $B_i(X)$ 成立时。

同样的有限计数用于有理霍奇张量时，取 $U=V,D=A$，两者投影和逆型都为霍奇张量，连通单值逐点固定全部有理霍奇张量。故这一核内的有理霍奇类**总是恰好一维**。不声称整个复数 $(p,p)$ 部分只有一维。

## 2 写出唯一直线

定义
$$
 \boxed{\displaystyle
 \Theta=\sum_{j=0}^{b}(-1)^j\frac{\binom bj}{\binom nj}
                   g_A^{b-j}g_V^j .}                                        \tag{1}
$$
在两种次数约定中都有
$$
 c(g_A^{b-j}g_V^j)=(b-j)(j+1)g_A^{b-j-1}g_V^j+
                 j(n-j+1)g_A^{b-j}g_V^{j-1},
$$
零系数项省略。相邻项消去，故 $c\Theta=0$。在 $A$ 上限制得 $g_A^b\ne0$。于是 $\Theta$ 张成上节有理霍奇线。以 $Q_W$ 升回张量后，它是 $Y^{2b}$ 上的纯有理霍奇类，余维 $bi$。若 $i$ 偶，两列按普通外幂取行列式，若 $i$ 奇，取辛体积，几何置换的 Koszul 号按上稿处理。从而
$$
         \Theta\text{ 有理代数}\quad\Longleftrightarrow\quad B_i(X).
$$

给定任意复线性反等距嵌入 $\phi:A_{\mathbb C}\to V_{\mathbb C}$，即 $\phi^*g_V=-g_A$，写 $\ell(x)=x+\phi(x)$。因 $v>a$，两个复经典空间总容许这种嵌入，不要求有理或霍奇相容。其图全迷向。所有 $G\mathcal R_{b-1}$ 在图上为零。直接计算
$$
      \ell^*\Theta
          =\left(\sum_{j=0}^b\frac{\binom bj}{\binom nj}\right)g_A^b
          =\frac{n+1}{n-b+1}\,g_A^b .
$$
末式用各项 $=\binom{n-j}{b-j}/\binom nb$。因在 $\mathcal R_b$ 有 $\ker c\oplus G\mathcal R_{b-1}$ 分解，$\ell$ 上只要检出一枚代数输入的非零矩形读数，奇数情形为非零顶阶楔读数，即已取得 $\Theta$。具体地，对 $Gc$ 的最小多项式分离零和非零特征值即可得到调和投影。各 $\mathfrak{sl}_2$ 串说明零特征空间确为 $\ker c$。作用在有理输入上得到的非零倍数为有理数，复反等距只用来判别是否为零。

## 3 不用扫描全部张量，实际返回一次逆

设已有某个非零有理倍数 $T=\lambda\Theta$ 的代数代表。将 $T$ 升为 $W^{\otimes 2b}$ 内的张量，按[偏迹引理第一节](./primitive-half.zh.md)在**全空间**上构成导数
$$
  L_T:W\otimes W\longrightarrow W^{\otimes 2b},\qquad
  S=\operatorname{Tr}_2(L_T^\dagger L_T),\qquad h=\operatorname{Tr}S .
$$
全部为有理代数构造。$T$ 被 $A,V$ 的完整等距群分别固定，故 $L_T$ 在 $A\otimes A$ 及 $V\otimes V$ 上均为零。在两块的紧等距群乘积下，$S$ 的两个对角块各为标量，交叉块为零。偶数时用完整正交群，包括维数一、二情形。因交换两输入只差一个符号，两个对角块的迹相等。

这里 $h>0$。取一枚非零的混合无穷小等距 $Z$，则 $Zg_A$ 为非零的纯混合型且 $Zg_V=-Zg_A$。$Z\Theta$ 中恰有一个 $V$ 位置的部分为
$$
                   (b+b/n)\,g_A^{b-1}(Zg_A).
$$
偶数时在 $A$ 正交基中，取一列含 $b$ 个 $A$ 位置，另一列含 $b-1$ 个 $A$ 位置和一个 $V$ 位置，便可按余子式读出每个混合分量。奇数时 $g_A^{b-1}\wedge-:A^\vee\to\Lambda^{2b-1}A^\vee$ 是同构。同样非零。故导数非零。

由此得到显式公式
$$
      S=\frac h{2a}P_A+\frac h{2v}P_V,\qquad
      \boxed{\displaystyle P_A=\frac{2av}{h(v-a)}S-\frac{a}{v-a}I_W .}
$$
这只需要 $T$ 的两份、已有投影、交型和逆型，不把未知的 $P_A,P_V$ 放入输入。按[双点摊开](./primitive-half.zh.md)取回 $X^2$，再补非本原部分，得到实际 Lefschetz 逆。这里的几何缺口仍是如何取得首枚非零输入。
