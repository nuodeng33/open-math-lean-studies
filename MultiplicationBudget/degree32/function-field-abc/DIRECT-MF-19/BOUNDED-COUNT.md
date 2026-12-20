# 小 K 时有界半差的全部方向和，及必有的双发散端

沿 [常数投影](K-DEGREE.md) 的 26 个一般实标签，取 \(q=\sqrt K>0\)。
用 [CONSTANT-ORIENTATION](CONSTANT-ORIENTATION.md) 的 \(\nu\) 和
\(N,H,Z\) 三个和。为与半差 N 区别，下文写作
\[
 (\mathfrak N,\mathfrak H,\mathfrak Z)
     =\sum_K \nu(1,\operatorname{sgn}s,\operatorname{sgn}(ks)).
\]
求和在同一充分小的正 K 截面上。各端的 s 都发散，换成 \(s-s_*\) 等价。
记 \(\varepsilon=\operatorname{sgn}\tau,\ e=\operatorname{sgn}A_9\)。
\(Z_9\) 是[上游第九次切口](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-index-zero.md)的符号和。

**定理。** 在全部去常数半差 N 有界的端上
\[
        \boxed{\mathfrak N=0,\qquad \mathfrak Z=11+e\varepsilon+2Z_9.}  \tag{1}
\]
于是对 **N 和四次旗 \((a,b)\) 同时发散** 的端，
\[
                        \mathfrak N=\varepsilon-e.                    \tag{2}
\]
特别是 \(A_9\tau<0\) 时，无论全部四个低余式项取一般值的哪种组合，
都有至少两条双发散实支。充分小的每个正 q 有至少 19 个不同的正则真逆。
这些逆输出的 s 尚不能统一指定。

确实 [十次](BOUNDED-TEN.md) 和 [九次、八次](BOUNDED-EIGHT.md)
给出所有有界半差，固定带号 q 时有 \(570+260+36+90=956\) 个这样的复逆。
[有限旗](SMALL-FLAGS.md) 的净数为 \(-\varepsilon\)，它们与 N 有界的端
不交，因为在有界旗上 \(N_{10},N_9,N_7\to0\)，若 N 有界则
\(\tau=-2\lim N_8 N_7=0\)。用半代数端的极限和总度 \(-e\) 相减即得 (2)。
若 \(e\varepsilon=-1\)，则八次页 \(h_9\) 至少有一个正根。
于是指定小正 q 的逆至少有变斜率 12 个、八次 4 个、有界旗 1 个及 (2) 的 2 个。
微分与守卫坏集在一般 26 项下只能给有限多个正 q，故也适用于最后一组。
§3 另给对指定 s 的结论。

## 1. 从原除法取向到十行

采用九次、八次页 §1 的 \(W,u,w,\ell,D\) 和 \(Z,H,V,P\)，
后四者在本节及下一节均是单点余量。记
\[
 {\cal D}(C_1,C_2)=\det
 \frac{\partial(\mathcal R_{15},\ldots,\mathcal R_9,\mathcal R_7,C_1,C_2)}
      {\partial(a,b,j,W_6,W_5,W_4,W_3,W_2,W_1,W_0)} .
\]
则在相应主元不为零的开部
\[
 \nu=-\operatorname{sgn}(u\,{\cal D}(\chi_{65},\chi_{63}))
    =-\operatorname{sgn}(\ell\,{\cal D}(\chi_{63},\chi_{53}))
    =-\operatorname{sgn}(c_3\,{\cal D}(F,\chi_{65})).                \tag{3}
\]

给第一式作定向核对。以 \(\mathcal R_{15}\) 解第七列 \(W_3\)，
主元 \(2q>0\)，余子式符号正。暂把除法页的多项式 W 记为 \(W_{\rm div}\)，
位移写 \(u_d,w_d\)。用 \(W=q(e_{\rm div}W_{\rm div}+V_{\rm div})\)
换剩下的七个半差槽为 \((L,u_d,w_d,g,v,n,t)\)。
这里除法常数 \(\eta\) 已用 \(S_8\) 解出。
三角对角元为 \((-q,-q,-q,-q,q,q,q)\)，行列式正。
由 [DIVISION (1)](DIVISION.md) 有
\[
    \mathcal R=K\{(S^\circ-S^0)W_{\rm div}+F_{\rm div}\},
     \quad (u,w,\ell)=-q(u_d,w_d,h+B_{15}).
\]
在本换元下 \(2(M-S)=K W_{\rm div}\)。第一式是在解出第十五项后，
\(W^2=K(e_{\rm div}W_{\rm div}+V_{\rm div})^2\) 直接代入。
故高七行依次为 \(S^\circ_{6,5,4,3,2,1}-S^0_{6,5,4,3,2,1},F_7\)
的正对角三角组合。前三行解 \(v,n,t\)，主元各为 2，
跨过六列的排列为偶。余下四行恰可用 \(E,D_2,D_1,P_7\)。
最后两行在消去高行后是 \((-qK G,qK J)\)，多一个负号，
与 \(u=-q u_d\) 的负号抵消，得到常数定向页 (1) 的取向。
后两种行变换的行列式由
\(w\chi_{63}-u\chi_{53}=\ell\chi_{65}\) 与
\(wF=c_6\chi_{65}-c_3\chi_{53}\) 得 \(\ell/u,c_3/u\)。

## 2. 逐组计算

**十次。** [交线页 §5](CROSS-LINES.md) 和十次页 §3 合计给
\[
 (0,-2\sum_i\Delta_i\operatorname{sgn}(R_3-B_iR_6-e_i),12).
\]
这里 i 只跑变斜率正尺度实形状。

**九次。** 记 \(J_9=\det\partial_{a_0,b_0,v}(H_{10},H_{11},H_{12})\)
和 \(V=\mathcal R_5\) 的极限值。每个正尺度实形状的两个 f 上
\[
        \nu=-\operatorname{sgn}(fJ_9),\qquad
        (\mathfrak N,\mathfrak H,\mathfrak Z)=(0,-2\operatorname{sgn}(VJ_9),0).
\]
确实 \(b=y-f/q\) 换列为负，\(\chi_{63},\chi_{53}\) 乘 \(q^2,q^3\)
后在 \(Z,H\) 上的主元积为 \(2f^7\)。余量行 7、8 交换为负，
把三个形状变量移过七个 W 槽也为负。剩下的主元积依次为
\((2f)^7,(-2f^2)^3J_9,-8/f^4\)。故 (3) 第二个行列式符号为
\(-\operatorname{sgn}J_9\)。再用 \(\ell\sim-f^3/q^2,\ k=-D/q,\ D\sim2f^3/q^2\)
和 \(s\sim V/(2fq)\) 即得。

**八次。** 写 \(h'=h_9'(v)\)，H 仍取第六余量极限。对八次页的两张图，
\[
                 \nu_{\rm I}=\operatorname{sgn}(t j h'H),\qquad
                 \nu_{\rm II}=\operatorname{sgn}(j h'H).             \tag{4}
\]
证明时在 (3) 的最后一个行列式前添 q 行及 q 列，
在第七余量之后添 \(Z-t Z_1=0\) 并在末尾添 \(Z_1\) 列，
主元 \(-t\)，余子式符号正。将 \(q,a,b\) 换为 \(t,r,Q\) 的行列式
分别为 \(-1/(tr),-2/(tr)\)，故与新增主元合计为 r 的符号。
在 F 和 \(\chi_{65}\) 上乘的 t 幂合为偶数。
以首行 q 最后求 t 的主元符号为 \(\operatorname{sgn}t\)，
这里 q 已取正，\(q(t)\) 分别有二阶和五阶非零首项。

剩下将 r 移过九列，又将 7、8 行对调，两负相消。
前九列 \((Q,j,W_6,\ldots,W_0)\) 的主元积为
\((-1)^7(4j)(2j)^7(4h'/j)\)，因为第七行化为
\(-2j^2 h_9(1/j^2)\)。末二阶块依次为 \(-40Q^2H,-120Q^2H\)。
于是 \({\cal D}(F,\chi_{65})\) 的符号为 \(\operatorname{sgn}(r t j h'H)\)。
用 \(c_3\sim-4Q/t^2,6Q/t^4\) 与 q 为正即得 (4)。

每个正根分别给出
\[
 \begin{array}{c|ccc}
     &\mathfrak N&\mathfrak H&\mathfrak Z\\\hline
 {\rm I}&0&2\operatorname{sgn}(j h'H\,C_1)&
       2\varepsilon\operatorname{sgn}(h'(3j^2r^2-2Q^2))\\
 {\rm II}&0&2\operatorname{sgn}h'&2\varepsilon\operatorname{sgn}h'
 \end{array}
\]
其中 \(C_1=H(-2Q^2+3j^2r^2)/(Q(Q+3jr))\)。
第一行选 \(Q/r>0\) 的那种 j，\(r=-V/(5H)\)，两个 t 反号，
\(k\) 的符号为 \(-\operatorname{sgn}(Q+3jr)\)。
第二行两个 j 对应的 t 反号，\(r\to\sqrt5\)，
s 的符号为 \(\operatorname{sgn}(Hj)\)，k 的符号为 \(\varepsilon\)。

将八次页 \(h_i\) 的变量写 \(v=\omega/\tau\)，令 \(f(\omega)=h_9(v)\)。
于是 \(h'=\tau f'(\omega)\)，并有
\[
 H=-2h_{10}/v,\quad V=-2(h_{11}-\omega h_{10}/2)/v,\quad
 3j^2r^2-2Q^2=
 \frac{3(4h_{11}-2\omega h_{10})^2-50\omega^2h_{10}^2}{400v h_{10}^2}.
\]
因此 I 的最后一列总和恰为 \(2Z_9\)。
由 \(h_9(0)=-A_9/2\) 及最高次项符号 \(-\varepsilon\)，
II 的最后一列总和为 \(e\varepsilon-1\)。合计得到 (1)。

## 3. 对全部指定常数的两端下界

在 [交线页定理二](CROSS-LINES.md) 的每个下界上，还可加
\(2n_9+4n_8+4m_{1,\sigma}\)，其中 \(m_{1,\sigma}\)
只数 (5) 的 \(h_*\) 与待测 s 同号的固定斜率正尺度实形状，
\(n_9,n_8\) 如[八次页](BOUNDED-EIGHT.md)。
这是因为全部这些真实有限支在小 K 端，而交线页已计入的
小 K 项只有 Q0。特别 \(e\varepsilon=-1\) 时，负端、正端分别
至少有 **46、32** 个有序正则真逆。未假定 (2) 的分支究竟去哪一端。

此外在全部一般资料上，(2) 连同有限旗的净数说明
小 K 中 **N 发散的实支净数始终为 \(-e\)**。若按是否经过有限 K 的
极点分段，不能将端的方向和直接换成中间常数的覆盖结论。

运行 `python -B bounded_count.py` 核验三角换元、行列号及切口等式。
本文用实代数曲线与已有有向度定理，未新增 Lean，也未判定 \(d(6)\)。
