# 471　从横向除子取出一枚能在原环内使用的范数等式

沿 [467](./467-tangent-pairs.md)–[470](./470-completed-planes.md)。设 $W$ 为非零相对读数的支，$D$ 为光滑底截面，$\lambda_i$ 各非零。已取到
$$
          Y_i=-b_i X_i+d_i t,\qquad b_i(0)=1,\qquad d_i(0)=\lambda_i .
$$
以下推广 [KS483](../K3Network/483-return-class.md)–[484](../K3Network/484-paired-module.md) 的四槽除子与双赋值法。这里同时控制所有 $h$ 枚赋值，不要求 $h=2$。

## 一　完成中的一份有向类确有非零倍数来自原环

在 $D$ 中写
$$
 \begin{gathered}
    a_i=d_i/b_i,\qquad \Psi=\Phi\prod b_i,\qquad M=\prod X_i,\qquad
    M_i=\prod_{j\ne i}X_j,\qquad\Delta=\prod X_i(X_i-a_i t),\\
    B=D[\xi]/(\xi^2-\Psi\Delta),\qquad \xi=\eta/\mathrm i^h.
 \end{gathered}
$$
$B$ 是 $H$ 在 $D$ 上的环，即 $U_D$ 按偶数换号群 $G$ 的商。两者及其完成均整且正规。确实在 $D$ 的完成中取单位平方根，令
$$
  u_i=\sqrt{b_i c_{X_i}/d_i}\,w_{X_i},\qquad
  v_i=\sqrt{c_{Y_i}/d_i}\,w_{Y_i}.
$$
则 $u_i^2+v_i^2=t$ 对所有 $i$ 成立。

在底中以 $X_i/a_i,t,z$ 作新形式参数，消去 $X_i/a_i=u_i^2$ 及 $t$，再取 $p_i=u_i+\mathrm i v_i,q_i=u_i-\mathrm i v_i$，得到的正是 470 的 $C_{h,d}$。不变环给 $\widehat B$。$U_D\to\operatorname{Spec}B$ 及其完成在余维一均无分歧，因为任何两枚 $A$ 在 $D$ 上的一阶独立，非平凡换号的固定集至少同时消失两枚。

取 $c^2=\Psi,c(0)=1$ 于 $\widehat D$，令 $\rho=\xi/c$。有
$$
         D_\pm=(t,\rho\mp M)\subset\operatorname{Spec}\widehat B,
                            \qquad\operatorname{div}t=D_++D_- .
$$
$D_+$ 拉到 $C_{h,d}$ 正是一轨坐标平面之和。因为 $t=0$ 选出全部 $2^h$ 平面，每个泛点的 $X_i$ 均非零，$\rho/M$ 取正负一，被单换号交换，且每支重一。故由 470，$\mathrm{Cl}(\widehat B)_\mathbf Q$ 恰由 $[D_+]$ 作基，拉回在有理系数下单射使用有限域扩张的范数。

另一方面，$\dim U_D=h+d+1$，$W$ 是其一张 Weil 除子。在 $B$ 上取其有限推前。再拉到 $U_D$，是所有偶号共轭之和，按泛次数计重。它在整个 $U$ 的读数是 $|G|\mu[W]\ne0$。由 [465 第一节](./465-last-four.md) 读数通过 Chow 群，故所推的除子不可能有非零倍数为主。

$\mathrm{Cl}(B)\to\mathrm{Cl}(\widehat B)$ 单射，因为秩一反身模平坦完成后仍反身，而完成后若自由，则原模按最小生成数和无挠性已自由。于是取整数倍消除分母和挠元，可得 $m>0$ 及 $B$ 上的秩一反身分式模 $L$，使
$$
                        \widehat L\simeq\mathcal O(mD_+).              \tag{1}
$$
没有要求 $\sqrt\Psi$ 本身代数下降。

## 二　同时保持各轴的值

令 $\tau$ 翻 $\xi$，$I=(t,M)\subset D$，$\mathcal M_0=B$，对 $r\ge1$ 令
$$
                      \mathcal M_r=I^r\oplus I^{r-1}\xi .
$$
按 KS484，存在对 $D$ 双线性的配对
$$
       B_0(s,y)=f s\tau(y)\in B,\qquad
       B_0(s,y)=\epsilon t^m s\tau(y)\ \text{于 (1) 的标架},
                         \quad\epsilon\in\widehat D^\times.            \tag{2}
$$
确实若 $L=\mathcal O(F)$，则 $F+\tau F$ 是其推前至 $D$ 后再拉回，在正则 $D$ 上推前为主，取对应分式 $f$。完成中同构 (1) 在商域上乘以分式，故变换后系数与 $t^m$ 同除子，又为 $\tau$ 不变，给 (2)。

在 $\widehat D$ 上以 $\nu_i$ 表 $(t,X_i)$ 总阶，延到 $\widehat B$ 为
$$
                \nu_i(v_0+v_1\rho)=\min(\nu_i(v_0),1+\nu_i(v_1)).
$$

这是 $\tau$ 不变的赋值，因在其它参数系数域中关系的初式
$\rho^2=M_i^2 X_i(X_i-\bar a_i t)$ 不可约，此处 $\bar a_i$ 是 $a_i$ 模 $(t,X_i)$ 后的单位。逐单项式比较给
$$
                    \bigcap_i(t,X_i)^r=(t,M)^r.
$$
故 $\widehat{\mathcal M}_r$ 在 $\widehat B$ 内由所有 $\nu_i\ge r$ 刻画。

写 $m=2l+e_0$，$e_0=0$ 或 $1$。由自配正则，$\widehat L$ 的每个元素在所有 $\nu_i$ 下至少 $-l$，可同时取等。确实置
$$
               N=M-\tfrac12 t\sum_i a_i M_i,\qquad
                           T=(\rho+N)/t^2.
$$
$N^2-\Delta$ 可被 $t^2$ 整除，所以 $T$ 在 $D_-$ 正则，在 $D_+$ 至多二阶极，其余余维一处无极。$N$ 在各 $\nu_i$ 下至少一，$\rho$ 的首项与它不能相消，故 $T^l\in\widehat L$ 且各值为 $-l$。

取实际子模
$$
                L'=\{s\in L:B_0(s,L)\subset\mathcal M_{\lceil m/2\rceil}\}.
$$
条件由有限个线性映射取核给出，故完成与此操作可交换。由 (2) 并用 $T^l$ 检验，
$$
         \widehat L'=\{s\in\widehat L:\nu_i(s)\ge0\ \forall i\},
                \qquad B_0(L',L')\subset\mathcal M_m .                 \tag{3}
$$
后一项用完成后检验再忠实平坦下降即可。

## 三　选两份实际截面

在 $\widehat L'$ 取
$$
                 s_0=1,\qquad y_0=M^l T^l((\rho+M)/t)^{e_0}.
$$
它们的极点及各轴赋值满足 (1)、(3)。取 $s,y\in L'$ 分别同余于它们模 $\mathfrak m_D\widehat L'$。定义
$$
           P=B_0(s,s),\qquad P'=B_0(y,y),\qquad Q+\xi Q'=B_0(s,y).
$$
由 (2)–(3) 在真实环中有
$$
      PP'=Q^2-\Psi\Delta(Q')^2,\qquad
              P,P',Q\in I^m,\quad Q'\in I^{m-1}.                       \tag{4}
$$
此外，按 $I^r/\mathfrak m_D I^r$ 的基 $t^{r-j}M^j$ 读系数，得
$$
             P\equiv e_*t^m\pmod{\mathfrak m_D I^m},\qquad
             [M^{m-1}]Q'=-e_*2^{l+e_0-1},\quad e_*=\epsilon(0)\ne0.     \tag{5}
$$
所列单项式成基由完成后最小单项式生成元即知。按 (3)，模 $\mathfrak m_D\widehat{\mathcal M}_m$ 可直接用 $s_0,y_0$ 算，交叉配对是 $\epsilon M^l(N-\rho)^l(M-\rho)^{e_0}$。令 $t=0$，在 $\rho=M,-M$ 分别得零和 $\epsilon\,2^{l+e_0}M^m$，差除 $2cM$ 即给 (5)。
