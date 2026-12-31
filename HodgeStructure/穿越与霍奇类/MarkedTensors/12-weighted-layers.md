# 任意正权、任意两层的整分母及完整交开补

**手证。** [第 07 份](./07-ambient-exponent.md)只涉及成对出现的 $1,d$ 和相邻两层。这里允许每个变量的权重不同，且允许两层之间相隔任意步。最后把它用于不同 K3 的乘积。全一权重时包含矩阵有经典的 [Wilson 整对角形](https://www.sciencedirect.com/science/article/pii/S0195669813800467)，可参看[后续工作](https://alco.centre-mersenne.org/articles/10.5802/alco.406/)。此处只求余核挠的最大不变因子，未求整个 Smith 标准形，亦未断言文献首创。

## 一　精确式

令
$$
 B=\mathbb Z[x_1,\ldots,x_n]/(x_1^2,\ldots,x_n^2),\qquad
 L=\sum_{i=1}^n w_i x_i ,
$$
$w_i$ 为任意正整数。取 $s\ge1,\ b=a+s\le n,\ a\ge0$。考虑整矩阵
$$
       M:B_a\longrightarrow B_b,\qquad y\longmapsto (L^s/s!)\,y .
$$
若 $a+b>n$，用补集转置将 $(a,b)$ 换成 $(n-b,n-a)$。两者非零 Smith 因子相同。以下设 $a+b\le n$。

对每个素数 $\ell$，**重新按该素数**给权排序，写 $v_i=v_\ell(w_i)$，$0\le v_1\le\ldots\le v_n$。空和为零。置
$$
 F(i)=\sum_{j=2a-i+1}^{2a+s} v_j-\sum_{j=1}^i v_j,\qquad 0\le i\le a .
$$
则
$$
 \boxed{\quad
 v_\ell\big(\exp(\operatorname{coker}M)_{\rm tors}\big)
     =\max_{0\le i\le a}\big(F(i)+v_\ell(s+i)-v_\ell(s)\big).
 \quad}                                                        \tag{1}
$$
左边指余核的挠子群的指数之估值，零群的指数取一。若改成普通乘法 $L^s$，在右边加 $v_\ell(s!)$。值得注意的是，超过第 $2a+s$ 位的权对答案没有影响。不同素数可以各自由不同的 $i$ 和不同的变量集合达到。

## 二　左逆给出上界

记 $w_I=\prod_{j\in I}w_j$，令 $z=M y$。给定 $a$ 元集合 $A$，取含 $A$ 的 $a+b$ 元集合 $P$，具体取 $A$ 外估值最低的 $b$ 枚。则
$$
 y_A=\sum_{\substack{J\subset P\\|J|=b}}
     \frac{(-1)^i s}{(s+i)\binom b{s+i}}
                      \frac{w_A}{w_J} z_J ,
                  \qquad i=|A\setminus J| .                      \tag{2}
$$
先约去对角权比。给 $A'$ 列，若 $A'\not\subset P$ 则贡献为零。否则设 $t=|A'\setminus A|$。$t=0$ 时 $\binom bs$ 份相同贡献之和为一。$t\ge1$ 时，满足 $J\supset A'$ 的行按 $i$ 分组，贡献总和为
$$
 \sum_{i=0}^t
    \binom ti\binom{b-t}{s+i-t}
       \frac{(-1)^i s}{(s+i)\binom b{s+i}}
 =
 \frac{s}{b(b-1)\cdots(b-t+1)}
       \sum_{i=0}^t (-1)^i\binom ti
            \prod_{u=1}^{t-1}(s+i-u)=0 .
$$
下标为负的二项式取零，此时右边相同位置的乘积也有零因子。最后一个和是次数小于 $t$ 的多项式的 $t$ 阶差分。这证明 (2)，也给出有理单射。

$A$ 外估值最低的 $b$ 枚均可取在前 $a+b$ 枚内。在 (2) 的每一项中，$J\setminus A$ 有 $s+i$ 枚，$A\setminus J$ 有 $i$ 枚。故
$$
                     v_\ell(w_J/w_A)\le F(i).
$$
$F$ 非降，因 $F(i+1)-F(i)=v_{2a-i}-v_{i+1}\ge0$。另外，
$$
      v_\ell\big((s+i)\tbinom b{s+i}\big)
                  \le\max_{s+i\le k\le b}v_\ell(k).
$$
见[第 07 份第四节](./07-ambient-exponent.md)，或 [PFCap.denominator](./PFIntegral/PFCap.lean)。取达到最大值的 $k$，用 $F(k-s)\ge F(i)$，(2) 所有分母都满足 (1) 上界。因为 $M$ 有理单射，余核挠的指数就是令所有整像的唯一有理原像都变整所需的最小公倍数。

## 三　每一档都有一份整目标

固定 $0\le i\le a$。先只保留以下两组变量
$$
        A_0=\{1,\ldots,i\},\qquad
        B_0=\{2a-i+1,\ldots,n\}.
$$
令 $k=s+i$，$D=\gcd_{J\subset B_0,\,|J|=k} w_J$。在这批变量上考察 $i\to i+s$ 的映射。取整目标
$$
 z=\frac1D\sum_{J\subset B_0,\ |J|=k} w_J x_J,\qquad
          x_J=\prod_{j\in J}x_j .
$$
记 $X_0=\sum_{j\in A_0}w_j x_j,\ Y_0=\sum_{j\in B_0}w_j x_j$，则
$D k!\, z=Y_0^k=((X_0+Y_0)-X_0)^k$。因 $X_0^{i+1}=0$，展开后每个非零项都含 $(X_0+Y_0)^s$，故 $z$ 在有理像内。

对 $A_0$ 坐标应用 (2)，$P$ 只含 $B_0$ 中的 $k$ 枚，故整目标只贡献一项。唯一有理原像在该坐标等于
$$
                \frac{(-1)^i s\,w_{A_0}}{(s+i)D}.
$$
其估值的相反数就是 $F(i)+v_\ell(s+i)-v_\ell(s)$，因为 $D$ 的估值取 $B_0$ 中最低的 $k$ 枚之和。

被丢开的中间 $2(a-i)$ 枚任意配对。将该整目标和它的有理原像同时乘上
$$
             \prod_{\{j,l\}}
                 \frac{w_j x_j-w_l x_l}{\gcd(w_j,w_l)} .
$$
这是整本原多项式，且被剩余变量的线性式消去。故乘上去后仍为原来 $a\to b$ 的目标及其原像。每一对可选一个 $\ell$ 进单位系数，从而保留所测分母。取 (1) 中最大档即得下界。$i=0$ 已给非负值，所以不会出现负指数。

## 四　不同 K3 及多道切割

令 $X=\prod_{j=1}^m S_j$，$S_j$ 是任意带原始丰沛极化 $h_j$ 的复 K3，$h_j^2=2d_j$。设
$$
       H=\sum_j c_j h_j,\qquad c_j\in\mathbb Z_{>0}.
$$
取 $Y$ 为 $s$ 份 $|H|$ 光滑横截的完整交，要求中间完整交也光滑。设 $U=X\setminus Y$。当 $2a<2m-s$ 时，
$$
 \boxed{\quad
 v_\ell\big(\exp H^{2(a+s)}(U,\mathbb Z)_{\rm tors}\big)
   =v_\ell(s!)+
       \max_{0\le i\le a}\big(F(i)+v_\ell(s+i)-v_\ell(s)\big).
 \quad}                                                         \tag{3}
$$
这里 $n=2m$，权为 $c_j,c_jd_j$ 的总表，每个素数分别排序。

由整弱 Lefschetz，$H^{2a}(Y)$ 全来自 $X$，$H^{2a+1}(Y)$ 因 $H_{2a}(Y)\simeq H_{2a}(X)$ 无挠而无挠。因此 Gysin 余核的挠就是所求群的挠。其映射是普通乘法 $H^s$。各槽如[第 07 份](./07-ambient-exponent.md)分成平方零的两变量块与被极化杀掉的二十个方向。固定 $t$ 处后者并选定基向量，得到去掉相应 $t$ 对变量、层数两端都减 $t$ 的独立块。若源为空则无挠。若源非空，第三节最后的本原配对乘子把这个块的每一个下界嵌入完整块。故完整块给出精确总指数，证得 (3)。

例如 $m=21,\ c_j=d_j=1$，始终在 $2(a+s)=42$ 的中维，$s=1,2$ 两次的二主指数都是 $2^4$，$s=20,21$ 两次都是 $2^{18}$。$s=20$ 也正好是[读数核不增](./11-deletion.md)的适用起点。两种指标不同，后者成立时前者仍可很大。

[有限检查](./verify_weighted.py)用局部消元核对 $n\le8$ 的全部层对和三组权重，每组检验五个素数，共 1800 次比较。它不代替上述一般证明。
