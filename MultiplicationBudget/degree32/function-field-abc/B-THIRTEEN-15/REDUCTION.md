# B13　六个奇槽的五式及归一化

取 $z=X^2$，沿用 [B9 §1](../B-NINE-15/README.md) 的 $E$ 及平移。
目标为 $L(z)+X O(z)\bmod E$，L 首一十六次，
$O=\sum_{i=1}^6 o_i z^i$。取 $C=z^4+Az^3+dz^2+rz+c$、首一六次 U、
至多六次 W 及 $n,\rho$，共 19 参，写
$$
              Y=C(U^2-n^2z)+(U+nX)W+\rho C \pmod E .               \tag{1}
$$
本页证明回读、精确消元和尺度方程。[无界图](UNBOUNDED.md)
另证解支数。有限归一乘子的计数见[主证明](README.md)。

## 1　回到有序 B

令 $J=[U/C]_+,\ K=[W/C]_+,\ w=W-CK$，
$\theta=[z^3]\,(U-CJ)$。当 $\theta\ne0$，令
$$
 e=w_3/\theta,\quad D=C+e,\quad B_0=(eJ-K)/2,\quad
 M=U-B_0,\quad N=B_0+nX,\quad V=W-eU+2DB_0+neX .
$$
$B_0$ 至多 z 二次，$V=w-e(U-CJ)+2eB_0+neX\in E$。
因此 $M+N=U+nX,\ D(M-N)+V=C(U-nX)+W$，
且 $\rho D-\rho C\in E$。
和 B9 一样，纯偶 D、M 两门可直接计算，不需通用第四门的非零主元。
其余用原 B 两乘。对 $\theta=0$ 可扰动源得到真门实像闭包。
先将 L、O 及 $C,U,W$ 各自平移 $z\mapsto z-L_{15}/16$，
并令 $\rho\mapsto\rho+n^2 L_{15}/16$，保持 n、$\theta$，下文均用平移后的量。

[reduction.py](reduction.py) 在 $n=\rho=1$ 与
$$
 C=z^4+z^3+z^2+z+2,\quad U=z^6-z^5+z^4+2z^3-2z^2+z+3,\quad
 W=\epsilon z^6+z^5+z^4+z^3+z^2+3z+2
$$
核对原式及回代。$\epsilon=-1,0,1$ 时 $\theta=1$，
按 B9 列序原 27 阶 Jacobian 分别为
$302976000,-364084416,134764416$。
故坏守卫及全图奇异源的模板像闭包至多 18 维。
在 $n\ne0,\theta\ne0$ 上，原参数还能由 $V_X/n$ 恢复 e，
从 $D,M,N,V$ 恢复 $C,U,W$，故不同的模板点给不同的有序参数。

## 2　精确消元

设 $K=a+kz+h z^2$ 并令
$$
       U'=U+K/2,\qquad \widetilde L=L+CK^2/4+Kw/2 .
$$
式 (1) 的偶部等价于
$\widetilde L=C(U'^2-n^2 z)+U'w+\rho C$ 模去 z 的零、一、二次。
沿 [B9 §1](../B-NINE-15/README.md) 对**未修改的 L** 定义
$f_i,g_i,R,P,Q,G,F$，即
$$
 \begin{aligned}
 f_i&=[z^{-i}]z^{-6}\sqrt{L/C},\qquad
 g_i=[z^{-i}]z^{-10}\sqrt{LC},\\
 R&=2f_7,\quad P=2(f_8+Af_7),\quad Q=2(f_9+Af_8+df_7),\\
 l_1&=g_1-2A,\qquad l_2=g_2-2Ag_1+3A^2-2d,\qquad
 G=g_{11},\qquad F=-2(g_{13}+l_1g_{12}+l_2G).
 \end{aligned}
$$
令 $\phi_i=[z^{-i}] z^6\sqrt{C/L},\
\psi_i=[z^{-i}] z^2 C\sqrt{C/L}$，负下标取零。
由 $\deg(\widetilde L-L)\le8$，
$$
 \sqrt{C\widetilde L}
  =\sqrt{CL}+\tfrac18 C\sqrt{C/L}\,K^2
               +\tfrac14\sqrt{C/L}\,Kw + O(z^{-6}).
$$
而 $[\sqrt{\widetilde L/C}]_+=[\sqrt{L/C}]_+$。
所以 B7 的首一除法无循环地给
$$
 \begin{aligned}
 U'&=[\sqrt{L/C}]_+,\qquad w=2([\sqrt{C\widetilde L}]_+-CU'),\\
 w_3&=R,\qquad w_2=P+h^2/4,\qquad
 w_1=Q+kh/2+3Ah^2/8,\\
 w_0&=2[z^0]\,(\sqrt{CL}-CU')+
          \big(k^2+2ah+2kh\psi_1+h^2\psi_2\big)/4 .
 \end{aligned}
$$
最后一式中的 $Kw$ 不贡献常数，因为其次数至多 5。
对 $j=0,1,2$ 置
$$
 H_j=\sum_{i,l=0}^{2}K_iK_l\psi_{i+l-1+j}
     +2\sum_{i=0}^2\sum_{l=1}^3 K_i w_l\phi_{i+l-5+j}.
$$
则 $\widetilde g_{11+j}=g_{11+j}+H_j/8$，且 $l_1,l_2$ 不变。
五个行多项式按次序为
$$
 \begin{aligned}
 V_*&=R+aA+kd+hr,\\
 Z_*&=P+h^2/4+ad+kr+hc,\\
 Y_*&=Q+kh/2+3Ah^2/8+ar+kc,\\
 D_*&=2G+H_0/4,\qquad B_*=4F-H_2-l_1H_1-l_2 H_0 .
 \end{aligned}                                                       \tag{2}
$$
取 $n\ne0$。则
$$
  h=o_6/n,\qquad k+Ah=o_5/n,\qquad a+Ak+dh=o_4/n .
$$
用这三个三角代换后，只需解
$$
       n(V_*,Z_*,Y_*)=(o_3,o_2,o_1),\qquad
                      D_*+n^2=B_*=0 .                                \tag{3}
$$
求得形状与 n 后回代 $U=U'-K/2,\ W=CK+w$，
$\rho=2(\widetilde g_{12}+g_1\widetilde g_{11})+2An^2$。
这些步骤与 B7 的有单位主元消元相同，保留局部重数。
若 $o_5\ne0$，模板本身自动有 $n\ne0$。
只在最后输出时模 E，整个推导没有把 E 当成理想。

## 3　趋于 B11 时的尺度式

记 $\epsilon=o_6,\ u=o_5\ne0$，
$(\lambda,\mu,\nu,\omega)=(o_4,o_3,o_2,o_1)/u$。
形状与各 $L_{16-i}$ 依次乘 $t^{1,2,3,4}$ 与 $t^i$。
下式的 $A,d,r,c$ 和行多项式均指伸缩后的量，**n 保持原值**。
将原 $a,k,h$ 依次乘 $t^6,t^5,t^4$，
令 $b=k+Ah=u t^5/n$。由权
$(7,8,9,11,13)$，(3) 等价于
$$
 \begin{gathered}
 \epsilon b=u t h,\qquad a+Ak+dh=\lambda t b,\\
            V_*=\mu t^2 b,\qquad Z_*=\nu t^3 b,\qquad
            Y_*=\omega t^4 b,\\
               D_*+u^2 t^{21}/b^2=0,\qquad B_*=0 .                  \tag{4}
 \end{gathered}
$$
在 $c$ 或其他形状量取 1 的射影图上把 $\epsilon b=u t h$ 保留为一行。
若 $b$ 有非零有限极限、乘子有界，取 $t=0$ 后直接把
$a=-Ak-dh$ 代入纯幂行 (2)。[脚本](reduction.py) 的 rows 是这五行
在 $L=z^{16}$ 的未代入式，top 是代入后的式子。
若 $b\to0$，不能直接丢掉 $u^2t^{21}/b^2$。

在本目录用正文同一 Python 环境运行以下命令。
脚本同时核对 $h=0$ 时与 B11 的五行恒等、形状权和三组有理源回代。
~~~sh
python -B reduction.py
~~~

## 4　与完整 27 维 B 图的衔接

同一换元给出一个可保留奇高槽的仿射表示。这里 C 和 U 改为 X 的首一
八次、十二次多项式，缺七次、十一次，满足
$U_7=C_3+C_6U_9+C_5U_{10}-2C_6C_5$。令 $E_0=\langle1,X^2,X^4\rangle$。
式 (1) 在**不要求 C、U 为偶**时仍可用，只需令
$$
        W=eU+C(qC+H)+Z,\qquad H,Z\in E_0 .
$$
另取 $n,\rho$。共 $7+10+2+3+3+2=27$ 参。
确实取
$$
 D=C+e,\quad 2B_0=-qC-H+qe,\quad
 M=U-B_0,\quad N=B_0+nX,\quad V=Z-eH+qe^2+neX .
$$
仍有 §1 两个因子恒等式，$B_0\in\langle D,E_0\rangle$，
七次约束不变。反向 $n=N_1-N_8 D_1$，
若非零则 $e=V_1/n$，再从 $B_0=N-nX$ 的首项定 $q=-2N_8$，
其余顺次恢复。这是在完整有序模型稠密开部的双有理换元。
当 $q=0$ 且 C、U 取纯偶、$\theta\ne0$ 时，恰好回到本文的任意六次 W。
相对六次 W 模板，完整图还包含 q、C 的三个奇槽和 U 的四个独立奇槽。

固定 C、U、n，只余九个仿射参数。九列独立当且仅当
$U\notin\langle C^2,CE_0,E_0\rangle$。
理由是八列共乘 $U+nX$，非零组合乘积至少十二次，
不会与最后的 C 列或 E 冲突。除 U 外的七列在乘以前有互异首次数。
退秩恰要求 $[U/C]_+$ 的一次项为零以及 $U\bmod C$ 落入 $E_0$。
因七次余项自动为零，实际另需六、五、三、一次四项为零，
可依次以 $U_9,U_6,U_5,U_3,U_1$ 为单位主元，是余维五条件。
这是完整图的坐标说明，尚未证明跨出本切片后的实覆盖。
