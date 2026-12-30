# 96　第二次真实交叉的统一有理下界

沿用[曲面输入 106](../KummerInput/106-return.md)的两层真实秩二核，第一层输出和它的实际对偶分别占一个三十二维实环面，第二次交叉在六十四个一次字母上进行。这里给出之前只知道严格为正的第二枚增量的一组**显式有理下界**。几何存在性仍以前述手证为条件。

旧八面中五负轴始终全额。令 r 表示第一次曲面变换后，在第一条新增轴上的实际归一迹。第二次变换、回到 h 后两条新增轴的归一迹分别记 $r_1,r_2$。各行都可取一份真实稳定丛，使下表同一行的三个不等式同时严格成立。

| 每块重数 n | 第一条剩余线的参数 b | $nu$ | $r_1>$ | $r_2>$ | $r_1+r_2-r>$ |
|---:|---:|---:|---:|---:|---:|
| $16$ | $9$ | $0.0007$ | $0.4243$ | $2.9\cdot10^{-6}$ | $2.7\cdot10^{-6}$ |
| $100$ | $22$ | $0.0015$ | $0.45343$ | $1.07\cdot10^{-6}$ | $9.3\cdot10^{-7}$ |
| $10^4$ | $216$ | $0.008$ | $0.459012$ | $6.3\cdot10^{-8}$ | $2.9\cdot10^{-8}$ |
| $10^6$ | $2160$ | $0.008$ | $0.459067$ | $6.5\cdot10^{-10}$ | $3.3\cdot10^{-10}$ |
| $10^{10}$ | $216003$ | $0.008$ | $0.459068$ | $6.5\cdot10^{-14}$ | $3.3\cdot10^{-14}$ |

u 是第二次卷积的形式参数。表头 $nu$ 表示 n 与 u 的乘积。第一次的形式参数为 $t=40908/(10^5\sqrt n)$。这些数用于建立严格有理余量，最后在开邻域内选真正的参数。本份不沿用[第 95 份](./95-rational-angles.md)的固定角度，而用[SpinGain 90](../SpinGain/90-exact-five.md)的角度趋零检验位置。表中增量是各自相对于本行第一次实际读数的增量，不以第一列下界代替 r。

## 一　第一次曲面变换的精确中心化

沿[SpinGain 89](../SpinGain/89-total-trace.md)式 (1) 的证明，在槽角皆零的形式位置工作。八面原标记由 $\mathcal P_i$ 表示，第一交叉二式为 $D_1$，它们都是实三十二维上的正交反对称矩阵，对应二式的欧氏范数平方十六。所有二式的公共整数倍率一律在各自这一步先提出。令 $m_0^2=9/8$。在单块十六字母上取该稿的 $B_n,Z_n,N_i$，记成 $b_0,z_0,v_i$。在两块上写
$$
 \begin{aligned}
   B &= b_0\otimes b_0,\\
   C &= z_0\otimes b_0+b_0\otimes z_0+
                  \tfrac12m_0^2\sum_i\epsilon_i v_i\otimes v_i,\\
   U_i^0&=m_0(v_i\otimes b_0+b_0\otimes v_i).
 \end{aligned}
$$
这里用物理坐标。正号系数约定为 $U_i=-\int_X\Xi_i M$，M 是去中心曲面二次行。

置 $\mathcal R_t=\exp(t\Lambda_{D_1})$，零次与一阶读数为
$$
 A=[\mathcal R_t B]_0,\qquad C_0=[\mathcal R_t C]_0,\qquad
 c=C_0/A,\quad d=c'/16,\qquad
 [\mathcal R_t U_i^0]_2=m_0 H\mathcal P_i .
$$
这里 $d$ 对 t 求导。两次卷积之间的初始点费用不确定，第一次卷积前记作 $0\le\tau_0\le10n$。写
$$
       w=\tau_0-1-c,\quad \nu=3/2+4b^2,\quad
       s=w+\nu,\qquad h_*=A'/(16A)-d/s .
$$
所有给定行都有 $A,H,w,-d>0$。对任意输入 L 定义
$$
                         J(L)=e^{-h_*D_1}\mathcal R_t L/A .
$$
第一次曲面核以后，把曲面标记按 $R_M$ 送回，记纯环面表为 Y，曲面二次行的九个正号读数为 $U_i$，曲面 Mukai 点行为 $(1-\tau_F)Y+Z$。第九曲面单位取 $\lambda_1/\sqrt\nu$，其对应二式取 $\mathcal P_9=-D_1$，使同号读数为正。直接代[曲面输入 02](../KummerInput/02-transform.md)式 (1)、(2) 得
$$
 \boxed{\begin{aligned}
 L_0&=C-cB,\qquad
        Y=J(B-L_0/s),\qquad \tau_F=1+w/(4s^2),\\
 U_i&=J(U_i^0)/(2s)\quad(i\le8),\qquad
        U_9=\sqrt\nu\, J(L_0)/s^2,\qquad
        Z=(\nu-w)J(L_0)/(4s^3).
 \end{aligned}}                                                       \tag{1}
$$
最后一式可单独核算。归一时在输出曲面扣掉 $\lambda_1/(2s)$ 后，点行为 $-wJ(B)/(4s^2)+\nu J(L_0)/(4s^3)$，再减 $(1-\tau_F)Y$ 得所写式。因为 $[J(L_0)]_0=0$，纯环面首类被 $h_*$ 准确扣去。于是 $Y_0=1,Y_2=0$，$U_i,Z$ 都无零次，且
$$
         [U_i]_2=m\mathcal P_i\ (i\le8),\qquad
         [U_9]_2=mr\mathcal P_9,\qquad
         m=\frac{m_0H}{2s A},\quad
         r=-\frac{\sqrt\nu\,d}{s^2m}.
$$

## 二　第二块取对偶后，所有二式迹都化为同一块上的内积

取[曲面输入 106](../KummerInput/106-return.md)的 $R_2=\operatorname{diag}(R,-R)$ 以及
$$
                       D_2=\begin{pmatrix}0&R_2\\-R_2&0\end{pmatrix}.
$$
在第二块作正交换元 $y'=R_2 y$。原标记下 $R_2$ 保持 B、C，按 $\epsilon_i$ 作用于 $U_i^0$，把 $D_1$ 变号。这由[SpinGain 87](../SpinGain/87-explicit-sixth.md)的 $R(b_0)=b_0,R(z_0)=z_0,R(v_i)=\epsilon_i v_i$ 及二式反交换号得到。B、C 的实次数均为四的倍数，$U_i^0$ 为模四余二。故再考虑第二块取整体对偶的号，由 (1) 得第二块 $Y,Z$ 恰仍为同一份 $Y,Z$，而九枚 $U_i$ 分别乘 $\epsilon_i$，其中 $\epsilon_9=-1$。第二次读数的目标二式也有同样的号。

用
$$
       I_u(A,B)=\sum_{j\ {\rm even}}
               (-1)^{j/2} u^j\langle A_j,B_j\rangle
$$
表示实三十二字母上的分次内积。令
$$
 \begin{aligned}
   L&=I_u(Y,Y),\\
   K&=2I_u(Y,Z)+\tfrac12\sum_{i=1}^9 I_u(U_i,U_i),\\
   H_i&=\tfrac1{16}\left(I_u(\Lambda_{\mathcal P_i}U_i,Y)
                                  + I_u(\Lambda_{\mathcal P_i}Y,U_i)\right).
 \end{aligned}
$$
交叉双收缩保留同组两字母时，须将另一组全部缩完，正是 $H_i$ 的两项。第二组的同一迹由交换两组得到，因两组次数均为偶数，保留该迹时收缩次数也为偶数。因此第二次卷积的旧迹和第一新增迹分别为 $H_1/L,H_9/L$。这里没有假定全部新二式都只有目标分量。

第二次共同的曲面额外均值在此形式位置确实为零。前八枚由同步性。第九枚由两块的反号给
$I_u(U_9,Y)-I_u(Y,U_9)=0$。第二次使用[曲面输入 106](../KummerInput/106-return.md)的 $\lambda_2$，$\nu_2=3/2$，与原九枚垂直。令第二轮张量选项费用 $0\le\tau_{02}\le2\tau_F$。新的曲面核分母和点行在 $D_2$ 上的投影为
$$
                 s_2=\tau_{02}+\tfrac12-K/L,\qquad
                 d_2=\frac1{32}(K/L)' .
$$
这里撇号对 u，除数为 $\|D_2\|^2=32$，取导同时扣了环面首类。按零角时的式子，取第二新增目标为 $-D_2$，回程后两条新增读数为
$$
         r_1=H_9/H_1,\qquad
         r_2=-\frac{\sqrt{3/2}}{16s_2 H_1}
                               \left(K'-K L'/L\right).               \tag{2}
$$

## 三　第一次输出纯四次的两个投影

设 $Y_4$ 是 (1) 的四式，记
$$
       q_P=-\langle\mathcal P_1^2,Y_4\rangle/16,\qquad
       q_D=-\langle D_1^2,Y_4\rangle/16 .
$$
此处平方均为外乘。在第一轮取固定 t 算出 c、s 后，定义一个独立变量 z，
$$
     F(z)=\left[\mathcal R_z (B-L_0/s)\right]_0,\qquad
     Q(z)=\left[\mathcal R_z \bigl(\mathcal P_1^2(B-L_0/s)\bigr)\right]_0 .
$$
对 z 求导时 c、s 固定。则
$$
 \begin{aligned}
  q_D&=-\big(F''(t)/A-240h_*^2\big)/16,\\
  q_P&=-\left(Q(t)/(A t^4)+16/t^2-2F'(t)/(A t)+16h_*^2\right)/16 .
 \end{aligned}                                                       \tag{3}
$$
说明第二式。$\mathcal P_1$ 与 $D_1$ 两枚单位反对称阵交换且正交，故在 $D_1$ 的十六个正交二平面上 $\mathcal P_1$ 分别为同号八份、反号八份。记 $E=B-L_0/s$。逐个二平面展开有
$$
 [\mathcal R_t(e^{a\mathcal P_1} E)]_0
   =(1-a^2t^2)^8\left\langle
             \exp\left(\frac{tD_1-a t^2\mathcal P_1}{1-a^2t^2}\right),
                E\right\rangle .
$$
对 a 求两次导即得
$Q(t)=-16t^2A+2t^3F'(t)+t^4\langle\mathcal P_1^2,\mathcal R_t E\rangle$。
扣环面首类时 $Y_4$ 再减 $h_*^2D_1^2/2$，用 $\|D_1^2\|^2=480,\ \langle\mathcal P_1^2,D_1^2\rangle=-32$ 得 (3)。第一式是对 z 求两次导的定义。计算 Q 时换到[SpinGain 80](../SpinGain/80-crossed-coefficients.md)的单块坐标，在每项上把 $P_1^2$ 插入第一块、插入第二块，及两块各插入 $P_1$ 乘二即可。

## 四　无需展开六十四字母的高次尾项

对实外形式取平方范数 $\|T\|_a^2=\sum a^j\|T_j\|^2$。写 $k=\sqrt n$，取
$$
             \alpha=3/(5k),\qquad \beta=1/(2k),\qquad x=u/\beta .
$$
把 (1) 中 J 当作从 $\|\cdot\|_\alpha$ 到 $\|\cdot\|_\beta$ 的算子。在每一个 $D_1$ 二平面上其未除 A 的偶块矩阵为
$$
          \begin{pmatrix}
              1&t/\alpha\\
              -\beta h_*&(\beta/\alpha)(1-h_*t)
          \end{pmatrix}.
$$
奇块的算子范数为 $\sqrt{\beta/\alpha}$，不大于偶块的最大奇异值。记这个二阶矩阵平方 Frobenius 范数为 j，则 J 的算子范数为
$$
             \frac1A\left(\frac{j+\sqrt{j^2-4(\beta/\alpha)^2}}2\right)^8 .
$$
这是十六个二平面的算子范数相乘。j 在 $h_*$ 上为凸二次式，取区间两端即可。记该上界为 T。由三角不等式能分别取
$$
 \begin{aligned}
  S &=2\|b_0\|_\alpha\|z_0\|_\alpha+
      \tfrac12 m_0^2\sum\|v_i\|_\alpha^2+|c|\|b_0\|_\alpha^2,\\
  N_A&=T(\|b_0\|_\alpha^2+S/s_{\min}),\\
  N_U&=T\max\left(
       m_0\|b_0\|_\alpha\max_i\|v_i\|_\alpha/s_{\min},
                                     \sqrt\nu S/s_{\min}^2\right),\\
  N_Z&=TS\max|\nu-w|/(4s_{\min}^3).
 \end{aligned}
$$
S 控制 $L_0$ 的 $\alpha$ 范数，后三数控制 $Y,U_i,Z$ 的 $\beta$ 范数。只需 $0\le\tau_0\le10n$。由 $w,s$ 的两端可取 $m_\pm,r_\pm$。由 (3) 给 $q_P,q_D$ 上下界，线性分量仅对 $1/s$ 两端取值，平方项另行用 $h_*^2$ 两端取值。

记
$$
 \delta_A=N_A^2 x^4,\quad
 \delta_U=\frac{2N_A N_U x^4}{\beta m_-},\quad
 \delta_K=(2N_A N_Z+9N_U^2/2)x^4,\quad
             K_0=-8m^2(8+r^2)u^2 .
$$
则对 $x\le1/2$，
$$
 \begin{aligned}
 |L-1|&\le\delta_A,& |uL'|&\le4\delta_A,\\
 |K-K_0|&\le\delta_K,& |uK'-2K_0|&\le4\delta_K,\\
 |H_1/m-1-q_P u^2|&\le\delta_U,&
 |H_9/m-r(1+q_D u^2)|&\le\delta_U .
 \end{aligned}                                                        \tag{4}
$$
前两行用分次 Cauchy 不等式及 $j x^j\le4x^4$ 对全部 $j\ge4$。因 $Y_2=0$，K 在二次只有九个 $[U_i]_2$ 的平方，系数正是所写 $K_0$。最后一行来自 $H_i$ 的定义及 $\Lambda_{\mathcal P_i}$ 的欧氏算子范数不超过十六，权重降两次多出因子 $1/\beta$。其二阶项只用 $[U_i]_2$ 与 $\Lambda_{\mathcal P_i}Y_4$ 的配对。

## 五　真正使用的有理比较

记 $p_\pm,d_-$ 分别是 $q_P$ 的上下界及 $q_D$ 的下界。由 (2)、(4) 取
$$
 \begin{aligned}
  h_\pm&=1+p_\pm u^2\pm\delta_U,\qquad
  c_* =8m_+^2(8+r_+^2)u^2+\delta_K,\\
  s_*&=\tfrac52+
       \frac{s_{\max}-\nu}{2s_{\min}^2}+\frac{c_*}{1-\delta_A},\\
  D&=\frac{r_+(p_+-d_-)u^2+(1+r_+)\delta_U}{h_-},\\
  G&=\frac{\sqrt{3/2}}{16 s_* h_+}\left(
       16 m_-(8+r_-^2)u-\frac4{m_-u}
       \left(\delta_K+\frac{c_*\delta_A}{1-\delta_A}\right)\right).
 \end{aligned}
$$
所有行都满足 $h_->0,\delta_A<1,p_+>d_-,G>0$。实际 $s_2\le s_*$，这是用 $\tau_{02}\le 2\tau_F$ 和 (1) 直接算得。$s_2\ge1/2$ 也由第二次卷积后的曲面能量非负给出。对数值的独立区间延拓，使用 $\tau_{02}\ge0$ 以及 $|K/L|\le c_* /(1-\delta_A)<1/2$ 同样够用。因此
$$
                  r_1\ge r-D,\qquad
                  r_2\ge G,\qquad
                  r_1+r_2-r\ge G-D .
$$
[核验脚本](./second_cert.py)只在有理数上工作。每次平方根用向下取整至十八位小数及再加一个最低位包围，所有界一律向外放宽。脚本还重新检查第一步全部零次和二式掩码。没有对未知的稳定项费用抽样。

## 六　从形式位置转到实际位置

曲面线取[曲面输入 106](../KummerInput/106-return.md)的两枚，特别地第一份的 $\xi(u,v)=(-1)^{u_1+v_0+v_1}$ 及第二份的 $\lambda_2$ 要按该稿选取。第一份、与其同参数的真实对偶、第二次核的全部集中性用该稿第 2、3 节。这里必须容许第一轮的两份固定端参数完全相同。各自由分量的非恒等性由相应 m 非零时的有理函数检验以及 m 为零时的单活跃叶检验分别给出。

只在零角形式表上用了 (1) 的精确奇偶性。实际角度下两张曲面的中心、卷积比和高次项可有偏差，但所有计算在给定次数上都是连续的有限陈表公式。第一轮费用在 $[0,10n]$，第二轮费用上界是第一轮费用及其它参数的连续函数。以这两个紧区间上的一致严格余量，选充分小的真实槽角及两次形式卷积比附近可用的有理值，便保持开头三列的严格比较。这个论证不假定所选稳定项的费用连续。最后按该稿第 5、6 节选择共同中心和两条有理目标近似，再做有限有理平均与零一陈处理，所需严格余量仍可同时保留。

这里提供的是两次变换的定量读数。第一枚可能略有损失，严格增加的是两枚之和。最后一行的第二枚保证值很小，不能把这份证明外推为逐步逼近单位。
