# 交换铅笔零端　有界八次因子时的最后一个极点区

本文沿用 [有界固定点](BOUNDED_ZERO.zh.md) 的 (B1)、变量和底域。原稿为研究提交 `ed51ebb7d351a327743404efc55f7700d727f322` 的 [B-EXCHANGE.md](https://github.com/nuodeng33/open-math-lean-studies/blob/ed51ebb7d351a327743404efc55f7700d727f322/MultiplicationBudget/general-degree/B-EXCHANGE.md)。保持有序，仍使用同一条正规化曲线。恒等式复算见 [large_q.py](large_q.py)。

**定理。** 在独立一般目标上，不存在 $t=0$ 的交换固定点同时满足实际八次因子 $C$ 的每个系数整、$q=N_8$ 有极点。十二次均值 $M$ 的低项不加先验界。因而结合 [SMALL_Q](SMALL_Q.zh.md) 与 [两族计数](FIXED.zh.md)，$C$ 有界的固定点合计恰为 1971。它们在零端的贡献为奇。此结论只针对该区域。

## 1　高行与有界坐标

令 $Z=q^2$，$H=|Z|\to\infty$，$\lambda=tq$，于是 $|\lambda|\ll\sqrt H$。这里 $a\ll b$ 表示 $a/b\to0$，$\lesssim$ 只表示有界比，$\asymp$ 表示两方向均有界。等式中的大 O 可以用正实尺度，均解释成离散赋值的阶比较。反号函数不能有非零有限极限，特别是对于不变的非零 $c$ 有 $|c|^2\not\asymp H$，因为 $c/q$ 反号。

保留 $A=C_6,B=C_5,\chi=C_3$ 和
\[
 L=X^4+kX^2+\ell X,\quad k=M_{10}-A,\quad\ell=M_9-B,\qquad
 h=\chi-A\ell-Bk+2k\ell.
\]
写 $D=(u,v)=(2k-A,2\ell-B)$，向量 $(x,y)$ 也表示 $xX^2+yX$。定义 $D\circ (x,y)=uy+vx$，与分支上的函数复合无关。记
\[
 K=L-D,\qquad C=LK+hX^3+G,\quad G\in E .
\]
对 $M$ 的系数作如下分解
\[
 M=B_0+Z(J+s),\quad B_0=C(L+a)+R,\quad\deg R\le6,\qquad
 J=K/2+j_0,\quad j_0=(G_4-a)/2.
\]
半差相应写成
\[
 N=q(C+T+b),\qquad
 s=[X^4](N/q-C),\quad T=sL+\widehat W ,
\]
其中 $\widehat W$ 只有二、一次。下列变量均由给定的 $C,M,N$ 唯一读出。先读首两行和第 28 行得到 $k,\ell,a$，按式定义 $J$ 和 $s$，再读 $R$。$R$ 没有七次项来自原门前缀。令
\[
 g=(R_6,R_5),\quad j=R_3-\ell R_6-k R_5,\quad
 W_i=(aK_i+2j_0 L_i-G_i+g_i)/2\quad(i=2,1),
\quad U=Z(\widehat W-W).
\]
这里 $g_2=R_6,\ g_1=R_5$。设
\[
 T_0=2B_0J-C^2-2CW
     = C(-hX^3-R_6X^2-R_5X+2a j_0-C_0)+R(K+2j_0).
\]
其第 11、10、9、7 槽依次为 $-h,0,-Ah,j-C_4h$。在活跃高行 $15,17,\ldots,30$ 有
\[
               Y_{\rm hi}=(CB_0^2-2C^2U+Z C T_0)_{\rm hi}.       \tag{D1}
\]
这是平方展开的精确式。涉及 $Zs$ 的多余项含 $C(B_0-CL)$，至多 16 次且无 15 槽。

说明有界性不能预设。第一步 $30$ 到 $24$ 行确定 $M_{10},\ldots,M_4$，只有 $M_4$ 多出 $Z/2$。接着 $23$ 至 $20$ 行在上述分解中逐行以主元 2 给出 $R_3,R_2,R_1,R_0$ 的有界性，此前 $R_6,R_5,R_4$ 已整。也可直接用 (D1) 从 $30$ 向下读到 $20$，因为 $CT_0$ 至多 19 次。于是 $19,18,17,15$ 四行依次给出
\[
                  H_1=Zh,\quad U_2,\quad U_1,\quad J_1=Zj
                       \quad\text{均有界}.
\]
其中 $CT_0$ 的四个对应系数为 $-h,0,-2Ah,j-(2C_4+A^2)h$。从 $Y_{30},Y_{29},Y_{27}$ 又有精确关系
\[
           h=\tfrac58uv+Y_{27}/3-7Y_{30}Y_{29}/24.
\]
所以 $u,v$ **都是单位**。否则独立高标签之间有非平凡关系。这个结论排除了后续使用 $uv$ 时潜在的零主元。

## 2　低行恒等式

设 $P=V/Z\in E$，$p=P_4,\ f=P_0,\ P=pL+D'+f$，其中 $D'$ 是二、一次向量；置 $m=2(b-as)$。原 (B1) 展开并除以 $Z$，整理得
\[
 (Y-CB_0^2+2C^2U)/Z
 \equiv C\{Z(J+s)^2+T_0+2sR-T^2-2bT-mC\}
       +(B_0+\lambda C)P+(ZK/2+\lambda T)P
                  \pmod{E+\langle C\rangle}.                       \tag{D2}
\]
实际略去的常数倍 $P$ 在 $E$ 内。左端系数都是 $O(H^{-1})$。

以下用 $S=|s|,\ M_* = |m|,\ \Lambda=|\lambda|,\ A_*=H+S^2+M_*$。把 (D2) 对首一 $C$ 作除法。
商的 8、6、5、4 槽给
\[
\begin{aligned}
 p&=s^2+m-Z/4+O(1),\\
 D'&=(Z/2-m)D+2s(\widehat W-g)+O(1),\\
 f&=(m-Z)s-\lambda p+O(A_*).
\end{aligned}                                                       \tag{D3}
\]
把商的 4 槽乘 $k,\ell$ 分别从 2、1 槽扣掉。由 $W$ 的定义，$m$ 的系数是 $W+O(1/H)$，$s^2$ 的系数是 $g$，得
\[
 0=s^2g+m\big(W+O(1/H)\big)-(Zs+\lambda m)D+
                                      O((1+\Lambda)(H+S)).          \tag{D4}
\]
商的 3 槽与余式的 7 槽给
\[
\begin{aligned}
 mh &= Zuv/2+2s j+O(1),\\
 0&=(s^2+Z/4)(D\circ g)+(s^2+m-Z/4)j+O(1+S).
\end{aligned}                                                       \tag{D5}
\]
例如 $[RP\bmod C]_7=p(j+D\circ g)+D'\circ g$，不会漏掉余式的七次槽。

记 $\rho(F)$ 为对 $C$ 取余后的 6、5、3 槽，$\rho_2$ 为前两槽。对三维向量置 $\psi(x,y,z)=z-\ell x-ky$。若 $P_+=pL+D'$，$ZK/2+\lambda T=\xi L+B'$，则
\[
          \xi=Z/2+\lambda s,\qquad B'=-ZD/2+\lambda\widehat W.
\]
对 $(\xi L+B')P_+$ 的余式，前两槽为 $\xi D'+\lambda p(sD+\widehat W)$，$\psi$ 值为 $-\xi p h+B'\circ D'$。故余下三行是
\[
\begin{aligned}
 0&=f g+\rho_2(RP_+)+\lambda p(sD+\widehat W)+\xi D'
                                                     +O(1/H),      \tag{D6}\\
 0&=f j+\psi\rho(RP_+)-\xi p h+B'\circ D'+O(1/H).                  \tag{D7}
\end{aligned}
\]
特别有
\[
 \rho_2(RP_+)=O(A_*),\qquad
 \psi\rho(RP_+)=O\bigl(|p|(|h|+|j|+\|g\|)+\|D'\|\bigr).
\]
这是因为去掉 $R_6,R_5,R_3$ 后只剩 $R_E\in E$，有 $\psi\rho(R_E L)=-hR_4$。

## 3　高行需要保留的维数

(D5) 第一式和 $h,j=O(1/H)$ 表明 $\max(M_*,S)\gtrsim H^2$。下面各情况都将推出 $g$ 的剩余为零。此时在剩余域 $R_3=0$，由 $h=0$ 确定 $\chi$。高行只取决于

* $C$ 的六个坐标（去掉 $\chi$），$k,\ell,a$ 三个，$R_E$ 四个；
* $U_2,U_1,H_1,J_1$ 四个。

这共 17 个参数。由于 $R_E\in E$，在 (D1) 的剩余值中可作
\[
       C\mapsto C+c,\qquad R_E\mapsto R_E-\tfrac32 c(L+a).
\]
$CB_0^2$ 的高行为 $C^3(L+a)^2+2C^2(L+a)R_E$ 的高行，线性变化相消，剩余项都至多 16 次且无 15 槽。$-2C^2U$ 的变化至多十次，$Z CT_0$ 的高槽写成 $H_1,J_1$ 后不涉及 $C_0$。因此可固定 $C_0=0$，剩 16 个参数。下文再给出两个独立条件，就与 15 个独立高标签矛盾。

注意 $W$ 的两个坐标在剩余域中可通过 $C_2,C_1$ 独立调节，每个斜率为 $-1/2$，不依赖 $C_0,R_E$。而 $\rho_2(R_E L)$ 可由 $R_2,R_1$ 独立调整。消去 $C_0$ 时它只加上 $D$ 的倍数。

## 4　$M_*\gtrsim S^2$

在此有 $M_*\gtrsim H^2$。由 (D4) 得 $\lambda$ 有界，因为 $H S\lesssim M_*$ 且 $H+S\ll M_*$，$D$ 的两个分量都是单位。(D5) 给出 $h=O((H+S/H)/M_*)$。(D7) 此时化成
\[
             m s j+Z m uv=o(H M_*).
\]
确实 $D'=-mD+O(H+S)$，$B'=-ZD/2+O(1)$。其余两项分别为 $O(M_*)$ 和 $O((H+S)(H+S/H))=O(M_*)$。$f-ms$ 也为 $O(M_*)$。于是 $sj/Z\to-uv$，必有 $S\gtrsim H^2$，从而 $H_1=Zh\to0$。

(D6) 除以 $ms$。这里 $\xi D'/(ms)=-\lambda D+o(1)$，须与 $\lambda p(sD+\widehat W)/(ms)$ 合并。得到
\[
            g+\lambda(s^2/m)D=o(1).
\]
当 $S^2\ll M_*$ 时直接给出 $g\to0$。当 $S^2\asymp M_*$ 时，(D5) 第二式给 $D\circ g\to0$，而 $D\circ D=2uv$ 为单位，故仍有 $g\to0$。(D4) 除以 $m$ 得 $W-\lambda D\to0$。于是 $H_1=0$ 和 $\det[W,D]=0$ 是第 3 节所需的两个条件。

## 5　$M_*\ll S^2$

这时 $S\gg H$。置
\[
               c=m/s,\qquad \epsilon=Z/s,\qquad C_*=|c|.
\]
有 $C_*\ll S$，$\epsilon\to0$。由 (D3) 得 $p/s^2\to1$。将 (D6) 除以 $s^3$，若 $\lambda$ 不趋零，除 $\lambda D$ 以外各项都是 $o(\max(1,\Lambda))$。其中 $\xi D'$ 的界是 $O((H+\Lambda S)(H+M_*+S))$，$fg$ 的界是 $O(M_* S+H S+(1+\Lambda)S^2)$。故 $\lambda\to0$。于是 (D4) 除以 $s^2$ 给出 $g\to0$，进一步有
\[
\begin{aligned}
 g&=\epsilon D-(c/s)W+o(C_*/S)+O(1/S),\\
 j&=(c/s)(D\circ W)-2\epsilon uv+
                              o(C_*/S+|\epsilon|),                \tag{D8}\\
 \lambda&=O\big((1+C_*)/S\big).
\end{aligned}
\]
第一式在 $c=0$ 时略去小 o 所在项，第二式用 (D5)，第三式用 (D6)、$p\asymp s^2$ 与 $g=O(|\epsilon|+C_*/S)$ 便可得到。为便于比较，记 $E_*=\max(1,C_*)$。由 (D3) 得
\[
 f/s^2=c+O(1),\quad
 D'=-csD+O(S),\quad \xi=Z/2+O(E_*),\quad B'=-ZD/2+o(1).
\]

### 5.1　$C_*\ll H$

此时 $g=\epsilon D+o(|\epsilon|)$，$j=-2\epsilon uv+o(|\epsilon|)$。(D5) 强制 $c\ne0$ 且
\[
                        c h/\epsilon\longrightarrow-7uv/2.
\]
将 (D7) 除以 $s^2$。$fj/s^2$ 中的主项是 $-2c\epsilon uv$，$B'\circ D'/s^2$ 的主项是 $c\epsilon uv$。合并后
\[
       -c\epsilon uv-\tfrac12 Z h
          =o(C_*|\epsilon|+H|h|).
\]
这里当 $C_*$ 较小时，$O(|\epsilon|+|h|)$ 仍可并入右侧。确实 $H|h|\asymp H|\epsilon|/C_*$ 且 $H/C_*\to\infty$。两项相消要求 $C_*^2\asymp H$。但 $c$ 不变而 $q$ 反号，矛盾。

### 5.2　$C_*\gg H$

由 (D8) 得 $j=O(C_*/S)$，故 (D5) 给 $h=O(1/S)$。于是 $H_1\to0$。(D7) 除以 $c^2 s$ 时 $f j/(c^2 s)$ 的剩余是 $D\circ W$。其余各项趋零。特别是 $B'\circ D'=O(H C_* S)$，$\xi p h=O(C_* S)$，$\psi\rho(RP_+)=O(C_* S)$。故 $D\circ W=0$。再加 $H_1=0$，已得到两个独立条件。

### 5.3　$C_*\asymp H$

令 $\eta=c/Z$，其剩余为非零。这里 $g,j=O(|\epsilon|)$，(D5) 给 $h=O(1/S)$，故 $H_1\to0$。将 (D7) 除以 $Z^2s$。前述界及 (D8) 给
\[
               \eta(\eta D\circ W-uv)=0
\]
于剩余域。因此 $\eta=uv/(D\circ W)$，$j/\epsilon\to-uv$。由 $J_1$ 整，$Z\epsilon=Z^2/s$ 也整，其剩余为 $-J_1/(uv)$。

这时由 (D6) 可将 $\lambda s=O(H)$ 加强为有界。直接除以 $s^2$，$fg/s^2$ 与 $\xi D'/s^2$ 都为 $O(1)$，因 $H|\epsilon|$ 有界。唯一仍可能发散的项是 $\lambda(p/s^2)s D$。在剩余域记 $\omega$ 为 $\lambda s$ 的值，$\tau$ 为 $Z^2/s$ 的值。(D6) 给
\[
   0=\rho_2(R_E L)+\eta\tau(D-\eta W)
                          +(\omega-\eta\tau/2)D .
\]
与 $D$ 取行列式，消去 $\omega$ 后得到
\[
               \det[\rho_2(R_E L)-\eta^2\tau W,\ D]=0 .
\]
此处 $\eta,\tau$ 已由 $W,D,J_1$ 决定。取 $R_2,R_1$ 时该式具有非零线性系数，与 $H_1=0$ 独立。前述常数平移只给第一列加上 $D$ 的倍数。仍至多 14 维。

至此所有速度均已覆盖，证明该有界八次区域内不存在 $q$ 发散的固定点。无界八次区域有独立的归一化问题，不能套用本页的 $H_1,J_1$ 有界性。
