# 二阶周期逼出完全交代表，并检出原来的本原类

这是一份手证。它处理任意光滑射影超曲面上的一类本原霍奇类。输入只用原类在一点的周期、一次降极点和二阶导数，不假设存在几何代表、消失法函数或某条代数变形曲线。限制在周期消去理想是完全交的情形。一般有理霍奇猜想仍未解决。

## 1　判据和实际产物

设 $n\ge2,\ d\ge3$，$S=\mathbb C[x_1,\ldots,x_N]$，$N=2n+2$。令 $X=V(F)\subset\mathbb P^{N-1}$ 光滑，$\deg F=d$，$h=c_1(\mathcal O_X(1))$。固定非零本原有理 $(n,n)$ 类 $\lambda$。记

$$
s=N(d-2)/2,\quad q=s-d,\quad
L(P)=\int_\lambda\operatorname{Res}\frac{P\Omega}{F^{n+1}},\quad
M(Q)=(n+1)\int_\lambda\operatorname{Res}\frac{Q\Omega}{F^{n+2}} .
$$

两个泛函在 $S_s,S_{s+d}$ 上定义，在其余齐次次数延零。积分表示同 $\lambda$ 杯积后取迹。写
$$
 I=\{g\in S:L(gP)=0\text{ 对所有 }P\in S\},\quad A=S/I .
$$

**结论。** 若 $I$ 由一条齐次正则列生成，且 $(n,d)\ne(2,3)$，则下列条件等价。

1. 在全体光滑次数 $d$ 方程的参数空间，$\lambda$ 的周期方程定义的解析概形芽光滑且约化。
2. 以下二阶检验通过
$$
                   M(I_d I_d I_{q})=0.                         \tag{1}
$$
3. $F\in I^2$。
4. 经齐次可逆换元，$I$ 有一组生成元 $a_1,b_1,\ldots,a_{n+1},b_{n+1}$，满足
$$
 F=\sum a_i b_i,\qquad 1\le\deg a_i\le d/2,\qquad
 \lambda=c\left([Z]-\frac{\deg Z}{d}h^n\right),\quad
 Z=V(a_1,\ldots,a_{n+1}),\quad c\in\mathbb Q^\times .          \tag{2}
$$
允许 $Z$ 作为完全交带有重数。特别地，$D=X\cap V(a_i)$ 已是检出 $\lambda$ 的奇异成员，次数可取 $\min\deg a_i$，且 $\operatorname{PD}(\lambda)$ 支撑在这同一成员上。此处并未保证 $D$ 只有节点。

在上述非例外范围内，只测试 $M(h_a h_b h_c P)$ 即可，其中 $h_a$ 取次数不超过 $d-2$ 的齐次极小生成元，$h_b,h_c$ 任取极小生成元，$P$ 补齐总次数。**这个生成元检验足以直接推出 (2)，连三次四维簇也适用。** 在三次四维簇上 $q=0$，原来的 (1) 是空条件，不能照搬等价表。

## 2　原类的两个行列式

用 Griffiths 留数与 Carlson–Griffiths 乘法公式，$J=(F_i)_i\subset I$，$F_i=\partial_iF$。$R=S/J$ 是 socle 次数 $2s$ 的 Artin Gorenstein 代数。$L$ 对应一份唯一到规范常数的 $P_\lambda\in R_s$，具体为 $L(P)=t(PP_\lambda)$，其中 $t$ 为顶次迹。$I/J=\operatorname{Ann}_R(P_\lambda)$，$A$ 是 socle 次数 $s$ 的 Artin Gorenstein 代数。关键还有
$$
                 P_\lambda^2\ne0\quad\text{在 } R_{2s}.         \tag{3}
$$
这是因为原始有理 $(n,n)$ 类的自交乘 $(-1)^n$ 严格为正，乘法公式将自交化成 $t(P_\lambda^2)$ 的非零倍。不能对任意复初值直接使用 (3)。

取齐次正则列 $u=(h_a)_{a=1}^N$ 生成 $I$，依 $e_a=\deg h_a$ 递增排列。由 $J$ 没有射影公共零点，$e_a\le d-1$，否则最多 $N-1$ 个较低次生成元就没有公共零点，违背高度定理。socle 给 $\sum e_a=Nd/2$。写
$$
                 F_i=\sum_b C_{ib}h_b,\qquad D_{ai}=\partial_i h_a,
$$
系数取齐次。需要以下两点
$$
                      \det D\ne0,\qquad\det C\ne0\quad\text{在 }A. \tag{4}
$$

为说明 (4)，若两条长度 $N$ 的齐次正则列 $g=Bu$，则 $S/(u)\to S/(g)$ 乘 $\det B$ 为单射，忽略次数平移。事实上这正是商满射 $S/(g)\to S/(u)$ 在 $\operatorname{Ext}^N_S(-,S)$ 的逆向映射，由 Koszul 链映射的顶外幂给出。短正合列中的核有有限长度，低于 $N$ 的 Ext 消失，故单射。对 $u=\operatorname{diag}(1/e_a)D x$ 应用得到 $\det D\ne0$ 在 $A$。对 $\nabla F=Cu$ 应用得到 $\det C\ne0$ 在 $R$，且被 $I/J$ 消去。$\deg\det C=s$，$R$ 中被 $I/J$ 消去的 $s$ 次部分对应 $A_s$ 的对偶，只有一维，故 $\det C$ 在 $R$ 正比于 $P_\lambda$。用 (3) 才能得出 $\det C\ne0$ 在 $A$。

## 3　从二阶导数恢复缺少的配对

取 $R_0\in I_q$。沿方程的局部平坦搬运，周期
$$
       F'\longmapsto\int_{\lambda(F')}\operatorname{Res}
                         (R_0\Omega/(F')^n)
$$
消于霍奇轨迹，其在 $F$ 的微分是 $G\mapsto-n L(R_0G)=0$。全部周期方程的公共一阶核是 $I_d$，由同一公式和 Griffiths 的留数描述得到。若周期概形光滑约化，每个 $I_d$ 方向均能积分成弧。上式二阶导数为 $nM(R_0G_1G_2)$，一阶项已零，极化得到 (1)。

现在只用 (1)。除 $(2,3)$ 外 $(n-1)(d-2)\ge2$，故 $q\ge d-2$。设 $e_a\le d-2$，$b,c$ 任意。因 $e_a\le q$ 且 $e_b,e_c\le d-1$，把补足次数的单项式拆成 $q-e_a,d-e_b,d-e_c$ 三段，就得
$$
                 M(h_ah_bh_cP)=0\quad\text{对所有 }P.           \tag{5}
$$
此后只用 (5)。这绕开了 $q=d-2$ 时三个高次生成元的乘积不一定能由 (1) 直接测试的问题。

由 (5)，$P\mapsto M(h_ah_bP)$ 下降到 $A$。用 $L$ 的完美配对得到唯一的
$$
                 B_{ab}\in A_{e_a+e_b-d},\qquad
                  L(B_{ab}P)=M(h_ah_bP).
$$
负次数视为零。这里只造 $e_a\le d-2$ 的行。Griffiths 降极点公式 $M(F_iQ)=L(\partial_i Q)$ 用于 $Q=h_aP$，含 $h_a$ 的项消去，得到
$$
                   D_{\text{低行}}=BC^\top\quad\text{在 }A.       \tag{6}
$$
公式使用的是原始周期，故无须随意选取 $P_\lambda$ 的多项式提升来计算二阶项。

由 (4)，在 $\det D$ 中将低行按 (6) 展开，至少有一项非零。相同的 $C^\top$ 行不能重复。因此有一份单射，将每个低行 $a$ 配给一个不同的 $b$，且 $e_a+e_b\ge d$。剩下的行均有次数 $d-1$，任意补成置换也有 $e_a+e_b\ge d$。对全部配对求和恰为 $Nd$，故每对均取等号。于是次数 $1$ 与 $d-1$ 的个数相等，且各次数与互补次数等重。

$B$ 在 $e_b=1$ 的列全为零。删掉这些列的方阵 $B_*$ 满足 $\det B_*\ne0$，否则在 $\det D$ 中用 (6) 展开前一组行得到零。每个行列式项总次数为零，故 $B_*$ 在 $A$ 中可逆。

令 $p=C^\top x/d$，Euler 公式给 $F=\sum h_bp_b$。由 (6) 及 $Dx=0\bmod I$，得 $Bp=0\bmod I$，因此 $e_b\ge2$ 的所有 $p_b$ 都属于 $I$。再微分 $F=\sum h_bp_b$，由 $\nabla F=0\bmod I$ 得
$$
                       \sum_{e_b=1}p_b\,dh_b=0\bmod I.
$$
这些一次式的微分在常数域上线性无关，有常数左逆，剩下的 $p_b$ 也属于 $I$。于是 $F\in I^2$。这里最终消去的是一次式系数，无须在有零因子的 $A$ 中约掉 $\det D$。

## 4　从平方理想到真正的循环

单从 $F\in I^2$ 出发，写 $F=u^\top W u/2$，$W$ 对称，$W_{ab}$ 次数 $d-e_a-e_b$。微分得 $\nabla F=Cu$，其中可取 $C\equiv D^\top W\bmod I$。由 (4)，$\det W\ne0$ 在 $A$。又 $\deg\det W=0$，故其为非零常数。

记 $W_0=W(0)$，$U=W_0^{-1}W-1$，则 $U_{ab}$ 的次数为 $e_a-e_b$，同次块为零，故严格下三角。$U$ 对 $W_0$ 自伴，有限二项展开 $T=(1+U)^{1/2}$ 给出齐次可逆换元，满足 $T^\top W_0T=W$。常系数 $W_0$ 只在互补次数间配对。次数 $d/2$ 的中间块维数为偶数，在复数域可拆成双曲对。于是在 $Tu$ 内再作同次换基即可写成 (2) 的方程，生成元仍是正则列。

为验证得到的正是原类，可直接用 [Villaflor Loyola 的完全交周期公式，定理 1.1、1.2 与命题 6.1](https://arxiv.org/pdf/1812.03964)。另一个核查如下。令 $\alpha_i=\deg a_i$，$\beta_i=d-\alpha_i$。一般元组上 $Z$ 光滑，法丛序列给
$$
 \int_X[Z]_{\rm prim}^2
 =\deg Z\,[t^n]\frac{\prod_i(1+\alpha_i t)}{1+dt}
       -\frac{(\deg Z)^2}{d}
 =\frac{(-1)^n}{d}\prod_i\alpha_i\beta_i\ne0 .
$$
固定各次数，令配对元组在 $\sum a_i b_i$ 光滑的开集上变化。该开集不可约。全部元组自动为正则列，因为若有射影公共零点则超曲面奇异。$Z$ 形成平坦完全交族，故基本循环类在光滑 $X$ 族里局部平坦，自交公式也适用于特殊纤维。任意变动一个 $a_i$ 或 $b_i$，$[Z]_{\rm prim}$ 保持霍奇，故 $(a_i,b_i)_d\subset I_{[Z]_{\rm prim},d}$，这里取所有 $i$。因 $s\ge d$，补齐至 $s$ 次得整个 $I\subset I_{[Z]_{\rm prim}}$。两者商环都 Gorenstein，socle 同次，包含必为相等。顶次泛函遂成比例，留数的完备性和两类有理性给出 (2)。

同一参数映射 $(a_i,b_i)\mapsto\sum_i a_i b_i$ 的微分像为 $I_d$。局部取一张横截此微分核的片，在周期轨迹中给出维数 $\dim I_d$ 的光滑芽，后者已经等于切维，故周期概形光滑约化。所用的已知正向结论可对照 [Kloosterman](https://arxiv.org/abs/2104.14845) 及 [Villaflor Loyola，例 2.1 与注 2.4](https://www.mat.uc.cl/~roberto.villaflor/pdf2/res/Small_codimension_components_of_HL.pdf#page=8)。

最后 $D$ 包含 $Z$ 且 $\int_Z\lambda=c\int_X[Z]_{\rm prim}^2\ne0$。若 $D$ 光滑，弱 Lefschetz 与 $h\lambda=0$ 给 $\lambda|_D=0$，矛盾。$h^n$ 也支撑在 $D$，因为 $[D]=\alpha_i h$。如需充分高次的节点成员，可对 (2) 用 Thomas 的向量丛构造，见 [Thomas，定理 1.1](https://arxiv.org/abs/math/0212216)。不能把任意低次奇异 $D$ 自动当作已验证的正规函数奇点。

## 5　与既有结果的边界

[Duque Franco 与 Villaflor Loyola](https://arxiv.org/abs/2112.14818) 已用二阶方法处理 Fermat 上的假线性类。[rStation 第 41 稿](https://rstation.ai/problems/hodge_conjecture/papers/41) 在六次四维簇特定次数型中以平方理想及非退化条件作为充分输入。本稿需要独立检查的逆向环节是 (5) 至 (6) 至平方理想，再由原有理类的自交强制常数矩阵非退化。它不依赖 Fermat 形式或预定的完全交次数型。不据有限检索主张首创。一般周期消去理想可以不是完全交，已代数的类也可以不通过 (1)。
