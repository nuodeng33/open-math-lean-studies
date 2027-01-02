# 周期与大球九　两张不同正面在任意张量次数共同固定的最大维数

取有理交型空间 $T$，维数 $b\ge4$，实签名 $(2,b-2)$。给正二平面 $P\subset T_\mathbf R$，让 $H_P$ 将它按角度旋转、在其正交补上恒等。记
$$
             C_j=\frac{\binom{2j}j}{j+1}.
$$

**双圆引理。** 对不同的两张正二平面 $P,Q$（忘记定向后仍不同），在 $(T_\mathbf R^{\oplus1}\oplus\mathbf R^s)^{\otimes l}$ 上，两个圆的共同不变量的维数至多为
$$
        c_l(b+s)=\sum_{j=0}^l\binom lj (b+s-4)^{l-j} C_j.             \tag{1}
$$
约定 $0^0=1$，$s$ 份为平凡模。当两面都在一份签名 $(2,1)$ 的三维空间中，必达等号。等号也就是该三维空间的整份特殊正交李代数不变量维数，按复化计算。

## 一　由两次旋转析出子代数

由 $P^\perp$ 负定，$Q$ 是一个 $P\to P^\perp$ 的图。对正负定内积分别取奇异值分解，可写
$$
   P=\langle e_1,e_2\rangle,\qquad
   Q=\langle c_1e_1+s_1 f_1,\ c_2e_2+s_2 f_2\rangle ,
$$
其中 $e_i,f_i$ 为相互正交的正、负单位向量，$c_i>0,\ s_i\ge0,\ c_i^2-s_i^2=1$，$s_1,s_2$ 不同时为零。将二向量视为斜算子，$x\wedge y$ 作用于 $v$ 为 $(x,v)y-(y,v)x$。记
$$
   A=e_1\wedge e_2,\quad B=f_1\wedge f_2,\quad
   U=f_1\wedge e_2,\quad V=e_1\wedge f_2.
$$
两个圆的生成元可取 $A$ 和
$$
           c_1c_2 A+s_1s_2B+D,\qquad D=s_1c_2 U+c_1s_2 V .
$$
以 $-\operatorname{ad}_A^2$ 作用到后项，恰留下 $D$。

若 $s_1s_2=0$，不妨 $s_2=0$，从 $A,U,[A,U]$ 已得到 $\mathfrak{so}(2,1)$ 作用在 $\langle e_1,e_2,f_1\rangle$ 上。若 $s_1s_2\ne0$，还得到 $B$。$\operatorname{ad}_A\operatorname{ad}_B$ 互换 $U,V$ 并乘同一符号，因此 $s_1c_2\ne c_1s_2$ 时可单独取到 $U$，也含有上述子代数。

最后 $s_1c_2=c_1s_2>0$ 时，复化后改用正交单位标架 $e_1,e_2,g_1=\mathrm i f_1,g_2=\mathrm i f_2$。已取得
$$
 A,\qquad B'=g_1\wedge g_2,\qquad
 D'=g_1\wedge e_2+e_1\wedge g_2,\qquad [A,D'] .
$$
这四个实斜算子在线性上独立，均与该四维块的复结构 $A+B'$ 交换。故生成其整个 $\mathfrak u(2)$；两张原生成元也在它的复化里。

## 二　紧形的特征标

第一种情形在复化后，将负向单位向量乘以 $\mathrm i$，即可取三维正交群的连通紧形。四维中取它的三维标准表示加一维恒等，特征标为
$$
                              (2\cos\theta)^2,
$$
这里 $\operatorname{SU}(2)\to\operatorname{SO}(3)$ 为共轭作用给出的双覆，$\operatorname{SU}(2)$ 的两枚特征值是 $e^{\pm\mathrm i\theta}$。作为单位四元数的球面平均，$\theta\in[0,\pi]$ 的密度为 $2\sin^2\theta/\pi$，故该特征标的第 $j$ 次矩为 $C_j$。可直接用
$\int_0^\pi \cos^{2j}\theta\,d\theta=\pi\binom{2j}j/4^j$ 后作两项相减。总特征标再加上 $b+s-4$；第 $l$ 次矩即 (1)，也就是不变量投影的迹。

最后一种情形在四维实标准模上取 $\operatorname U(2)$。以 $\operatorname{SU}(2)\times\operatorname U(1)$ 覆之，记后一个独立均匀角为 $\phi$。标准模复化是两维标准模与其共轭之和，特征标为
$$
                        4\cos\theta\cos\phi .
$$
奇矩全为零，第 $2k$ 次矩为 $\binom{2k}k C_k$。此数不超过 $C_{2k}$。确实两数在 $k=0$ 时相等；将右左两数各由 $k$ 增至 $k+1$ 的倍率比较，交叉约掉共同正数后差为
$$
 (4k+1)(4k+3)(k+2)-2(2k+3)(2k+1)^2
                         =k(8k+7)\ge0.
$$
加回平凡项 $b+s-4\ge0$，每个总矩仍不大于 (1)。这也说明为何不得把所有两圆都当成含有在三维标准槽作用的正交子群。

## 三　K3 的完整上同调

极化 K3 取 $b=21,T=h^\perp$。记 $M_{l,p}=H^{2p}(S^l,\mathbf Q)$。将两个圆都延伸到 $H^*(S)$，在零次、顶次和极化上恒等。则对 $M_{l,p}$，同一双圆界为
$$
      q_{l,p}=[x^p]\sum_{j=0}^l\binom lj C_j x^j(1+18x+x^2)^{l-j}.
                                                                    \tag{2}
$$
确实在一次二次上同调中取四维块后，还剩十八个恒等位置；其余两次的次数各贡献 $1,x^2$。逐项套用两种矩比较即得。两面不同而同处三维时，(2) 仍取等。只考察 $T^{\otimes l}$ 时用 $c_l(21)$，其中平凡位置数为十七。
