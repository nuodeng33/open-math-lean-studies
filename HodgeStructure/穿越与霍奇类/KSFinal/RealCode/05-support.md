# 缺失一层时，实际支撑的奇点必须补出多少

本节专取偶校验例的 $t=1$。写 $X=\prod_{i=1}^r S_i$，$n=\dim X=2r$，$M\subset H^n(X)$ 是负号乘积对应的有理不可约分量。其 Hodge 余维为一，最高端
$$
                      h^{n-1,1}(M)=3r .                         \tag{1}
$$
确实恰有 $r$ 个相差一处的取向，每份唯一未活跃的三维分量给三重性。取 Hodge 投影 $\pi_M$，令它在全部 $\bigotimes_i T_i$ 之外为零。

**结论。** 若 $M$ 有广义霍奇猜想要求的支撑，则有一个约化不可约除子 $D\subset X$，真正依赖每一个参数，且对其解消 $\nu:\widetilde D\to D$ 有
$$
 \dim_{\mathbb C}\operatorname{coker}\left(
 H^{n-2}(D,\mathbb C)\xrightarrow{\nu^*}H^{n-2}(\widetilde D,\mathbb C)
             \right)^{n-2,0}\ \ge\ 3r.                         \tag{2}
$$
这里上标指在光滑端对普通上同调像取商后的纯 Hodge 分量。特别地，不能全部用光滑除子，甚至不能全部用仅有有理奇点的除子。对三曲面至少需要九个不来自奇异除子普通上同调的全纯四式。这是在找支撑时对其异常部分的量化要求。

## 1　真正供应目标的一个除子

将支撑取有限个不可约成分之并。有支撑类的像在 Poincaré 对偶下来自支撑的 $H_n$。因母空间同调为纯权 $-n$，由混合 Hodge 结构严格性只需用支撑同调的权 $-n$ 部分。该部分可由各不可约成分的光滑射影解消，以及必要时更低维闭集的解消供应。一个简证是用解消的抽象吹起方块同调长正合列。若解消在 $Z$ 外为同构，则 $H_n$ 中来自解消与 $Z$ 的像的商嵌入例外部分的 $H_{n-1}$，后者权至少 $-n+1$。对 $Z$ 递归即可；并集也可用 Mayer–Vietoris。

余维至少二的光滑来源经推前只给 Hodge 余维至少二的部分，投不到 $M$。因此至少有一枚约化不可约除子 $D$，写 $\iota:D\to X$，使
$$
 \pi_M(\iota\nu)_*:H^{n-2}(\widetilde D)(-1)\to M
$$
非零，由有理不可约性满射。

若 $D$ 来自漏掉一张曲面的乘积，则取乘积解消。投到其余 $r-1$ 张曲面的全部超越张量时，输入先在其上给余维一支撑。但其余曲面乘积的全部超越张量有理不可约且含最外层全纯方向，因为任意真子族换号独立。故这个投影只能为零。于是 $D$ 线丛的每一张曲面分量都非平凡。

## 2　普通上同调的推前投不到全超越张量

这里给出适用于任意射影 K3 乘积的论证。设约化不可约除子 $D$ 的线丛在每个位置都非平凡。则复合
$$
 H^{n-2}(D)\xrightarrow{\nu^*} H^{n-2}(\widetilde D)
  \xrightarrow{(\iota\nu)_*} H^n(X)
  \longrightarrow\bigotimes_i T_i
                                                               \tag{3}
$$
为零。若 $D$ 充足，这是由弱 Lefschetz 得到的通常结论；下面也容许多处为椭圆束。

因为 $H^1(S_i)=0$，$\mathcal O_X(D)=\boxtimes L_i$。每个 $L_i$ 有截面且无固定曲线；否则固定曲线拉回后的除子包含在不可约 $D$ 中，与各位置都非平凡矛盾。故每个 $L_i$ 非零且 nef。平方正时取充分高幂给到正常射影曲面的收缩，平方零时给椭圆铅笔到 $\mathbb P^1$。这是 K3 的线性系结论，参见 [Huybrechts 第 2 章](https://www.math.uni-bonn.de/people/huybrech/K3Global.pdf#page=32)。取共同幂后记这些映射为 $f_i:S_i\to B_i$，连通纤维，$L_i^m=f_i^*H_i$，$H_i$ 充足。令 $f:X\to B=\prod B_i$。由投影公式，定义 $mD$ 的截面从 $B$ 上拉回，记相应的充足 Cartier 除子为 $H$。有 $f^*H=mD$，$B\setminus |H|$ 仿射。

在可构造复形范畴取
$$
 K_i=R f_{i*}\mathbb Q_{S_i}[2],\qquad
 K=\boxtimes_i K_i=R f_*\mathbb Q_X[n].
$$
有逐位置的直和因子 $P_i$，为中间 perversity 的 perverse sheaf，使得 $H^2(S_i)$ 到 $T_i$ 的投影经过 $\mathbb H^0(B_i,P_i)$。

* 若 $B_i$ 为曲面，$f_i$ 半小，直接取 $K_i$。半小性来自一般纤维零维且只有有限个例外点上有一维纤维。
* 若 $B_i$ 为曲线，用单位与一枚相对正的代数除子类，从 $\mathbb Q_{B_i}[2]\oplus\mathbb Q_{B_i}[0]$ 映入 $K_i$。用沿纤维的迹及同一除子给出反向映射。具体地令 $l$ 为归一到纤维次数一的有理除子类，输入为 $(1,l)$，读出为 $(f_{i*}(l\cup -),f_{i*}(-))$。复合为对角线一的上三角矩阵，故可劈开。这两个因子在 $\mathbb H^0$ 都只给除子。其余直和因子 $P_i$ 为 perverse：在光滑开集上仅余 $R^1[1]$，在整曲线上普通上同调层没有正次且零次至多有限点支撑。对偶复形是自对偶的 $K_i$ 的直和因子，在开集上同样只余一次局部系统的平移，因此也满足同一支撑条件。

令 $P=\boxtimes_iP_i$，它是 perverse 直和因子，且积上的超越投影只需读出 $\mathbb H^0(B,P)$。设 $j:|H|\hookrightarrow B$。由仿射补上的 [Artin 消失](https://www.math.stonybrook.edu/~mde/MyPublishedPapers/PCMI_2015_Lecture_Notes.pdf#page=23)，
$$
          \mathbb H^{-2}(B,P)\xrightarrow{\sim}
                     \mathbb H^{-2}(|H|,j^*P).
$$
因为长正合列两侧所需的紧支撑超上同调次数分别为 $-2,-1$。这里不要求 $H$ 或 $D$ 横截任何分层。

最后需核对与普通除子推前的相容性。$H$ 的局部化首陈类给出态射
$$
                   j_*\mathbb Q_{|H|}[-2]\longrightarrow\mathbb Q_B .
$$
它由线丛截面拉回 Thom 类定义，所以即使 $B$ 或 $H$ 奇异也可用。张量任意可构造复形 $K$，得自然态射 $j_*j^*K[-2]\to K$。因此它与直和因子投影交换。对眼前的 $K$，由固有基变换与投影公式，所诱导的映射
$$
                   H^{n-2}(D)\longrightarrow H^n(X)
$$
为拉回截面的局部化首陈类所给的普通推前，等于 $m(\iota\nu)_*\nu^*$。也可对任意互补次数类配对核对：局部化首陈类与 $[X]$ 作 cap 积给 $m[D]$，普通类与母空间类在 $D$ 上相乘后对 $[D]$ 积分，等同于二者拉到 $\widetilde D$ 后积分。此处只将 $D$ 的**普通上同调**作为输入，没有把解消的全部上同调误认成普通上同调。

投到 $P$ 后，输入已由母空间延来。对延来的输入，再作上述自然态射就是母空间上乘 $[mD]$。而 $[D]$ 是各位置除子之和，乘后无论如何投不到每个位置均为超越二次的张量。这就证明 (3)。

## 3　解消必须提供新方向

由第一节的满射与严格性，解消上的 $(n-2,0)$ 部分须满射到 $M$ 的 $(n-1,1)$ 部分。第二节说明来自普通上同调的整个像都在核中。结合 (1) 得 (2)。

若 $D$ 仅有有理奇点，则它为 Du Bois，且 $\mathcal O_D\simeq R\nu_*\mathcal O_{\widetilde D}$。由 Deligne–Du Bois 理论，$\mathrm{Gr}_F^0H^{n-2}(D,\mathbb C)=H^{n-2}(D,\mathcal O_D)$，且在解消同一分次上为同构。因此普通上同调的像含解消全部 $(0,n-2)$ 部分，取复共轭亦含 $(n-2,0)$，与 (2) 矛盾。参见[有理奇点与 Du Bois 性](https://people.math.harvard.edu/~mpopa/265/Math265-notes.pdf#page=42)及[上同调说明](https://diposit.ub.edu/bitstreams/88862fd8-5603-41fa-82c8-7f2d55788f72/download#page=11)。

本节是几何手证，涉及带支撑的自然态射及混合 Hodge 结构，未作 Lean 形式化。所得条件并未排除有严重奇点、非正规甚至有大例外部分的除子。
