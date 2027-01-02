# 去掉零系数十六　只删一面可给出原簇高次核的逐类提升

沿[第十五份](./free-kernel-XV.zh.md)。记 $V=V_m$，$F_i=\{c_i=0\}$，$F=\bigcup F_i$。置
$$
               V^\dagger=V-F_m,\qquad V^\circ=V-F .
$$
本页证明对
$$
                  d<k\le \min(2d,d+q-1),\qquad b=2\delta_m+k
$$
有实际的混合霍奇结构同构和单射
$$
     T^{k-1}(S)(-\delta_m-1)
       \xleftarrow[\ \operatorname{res}_m\ ]{\ \sim\ }
         e_m H^b(V^\dagger)\ \hookrightarrow\ e_m H^b(V^\circ).
                                                                         \tag{1}
$$
左侧最后的 $-1$ 为除子的留数扭。即便 $T^{k-1}(S)$ 中的类本身全部是乘 $h$ 的像，右边仍单射。

## 一　单删一面

用闭开正合列
$$
 e_m H^{b-2}(F_m)(-1)\to e_m H^b(V)\to e_mH^b(V^\dagger)
        \to e_m H^{b-1}(F_m)(-1)\to e_m H^{b+1}(V).
$$
由第十五份 (1)、(2)，左箭头是 $2h:H^{k-2}(S)\to H^k(S)$，因 $k>d$ 满射。右箭头是 $2h:H^{k-1}(S)\to H^{k+1}(S)$。当 $k=2d$ 时右侧目标为零，仍相同。因此留数给 (1) 的左同构。

## 二　最低支撑权只需两两相交的关系

对任一光滑复代数簇 $V$ 中有限批闭集 $Z_i$，置
$$
           A_l(Z)=W_l H_Z^l(V).
$$
则有右正合列
$$
       \bigoplus_{i<j} A_l(Z_i\cap Z_j)\longrightarrow
          \bigoplus_i A_l(Z_i)
                  \longrightarrow A_l\Big(\bigcup_i Z_i\Big)\to0,        \tag{2}
$$
首箭头按同一输入往两端取差。确实两集合时为带支撑的 Mayer–Vietoris，末尾的下一个群权至少 $l+1$，见第三份。逐个加入时，已有并集与新增集合的交又是所有新两两交之并。按两集合满射的归纳把相交上的任一输入提到这些两两交之和，扣掉它们给的关系，余项只在旧集合之间相消，用旧正合性即可。

应用到 $Z_i=F_i,\ l=b+1$ 并取全负号。每一枚 $e_m A_l(F_i)$ 都按第十五份对应 $H^{k-1}(S)(-\delta_m-1)$，每一对的交对应 $H^{k-3}(S)(-\delta_m-2)$，因为各档均纯。两条箭头去掉 (2) 自带的符号后均为 $2h$，直接用第十五份 (2) 的首档。故按这些坐标将所有单项相加，得到定义良好的映射
$$
           e_m A_l(F)\longrightarrow H^{k-1}(S)(-\delta_m-1).
$$
特别每份 $e_m H^{b+1}_{F_i}(V)$ 向 $e_m H_F^{b+1}(V)$ 都单射。

## 三　回到全开部

若 $\xi\in e_m H^b(V^\dagger)$ 限到 $V^\circ$ 为零，考虑闭开正合列中连接箭头的自然性。将 $F_m\subset F$ 代入，两侧连接箭头给交换方块
$$
 \begin{array}{ccc}
 e_m H^b(V^\dagger)&\longrightarrow &e_m H^{b+1}_{F_m}(V)\\
 \downarrow&&\downarrow\\
 e_m H^b(V^\circ)&\longrightarrow&e_m H_F^{b+1}(V).
 \end{array}
$$
右侧单射已证，故 $\xi$ 的留数为零。第一节说明 $\xi=0$。这样只用最低权上的二集合正合列就得到了 (1)，未对整个谱序列的高阶微分作假设。

这份提升是单删一枚坐标面所得的唯一上同调原像。它将成为下一份的高权输入，没有把这一提升当作普通代数循环。
