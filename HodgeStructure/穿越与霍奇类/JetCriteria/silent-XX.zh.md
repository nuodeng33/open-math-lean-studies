# 同一张参数曲线上整读数的最少份数

**工作手证，待独审。** 保持 [XIX](./silent-XIX.zh.md) 的 $X=E^{2p}$、$K'=\overline{k(t)}\subset\mathbb C$ 及 (1) 分解。对 $v\in H^{p,p}$，记 $s_\ell(v)$ 为最小 $s\ge0$，使得存在
$$
            v=\sum_{\nu=1}^s c_\nu r_\nu,\qquad
          c_\nu\in\mathbb C,\qquad r_\nu\in\mathcal R_\ell .
$$
等式在 $H^{2p}/F^{p+1}$ 内成立。中间低次分量必须抵消。每个 $r_\nu$ 都取自同一单支曲线、同一泛函和同一权上的整 $K_0$ 类。不存在时计 $+\infty$。

## 一　计数公式

在 XIX 各份 $(T_q)^{p,p}$ 上，按所取 $K$ 基读出 $v_{q,l}\in\mathbb C$，$1\le l\le m_q$。对 $j=0,\ldots,p$ 设
$$
   W_j=\operatorname{span}_{K'}\{v_{q,l}:q\ge\max(1,j)\}\subset\mathbb C,
                     \qquad t_j=\dim_{K'}W_j .
$$
特别 $W_0=W_1$，没有把 $q=0$ 的自由输出算入。各份变换 $K'$ 上的基不影响这些数。则
$$
 \boxed{\quad
 s_\ell(v)=
 \begin{cases}
    +\infty & \text{若有 } q\ge\ell \text{ 的非零坐标},\\
    \displaystyle\max\left(\mathbf1_{v\ne0},\sum_{j=0}^p t_j\right)
                                           & \text{其余情形}.
 \end{cases} \quad}                                             \tag{1}
$$
例如只有一枚 $q>0$ 的非零坐标时，可行的最小 $\ell$ 和任意可行 $\ell$ 时的最小 $s$ 都恰为 $q+1$。来自不同 $q$ 的有限多枚非零坐标若全是同一复数的 $K'$ 倍，联合最小值只取其中最大 $q$ 再加一。若这些坐标反而在 $K'$ 上线性独立，且 $q>0$，则联合最小份数是各项 $q+1$ 的和。

## 二　换成微分矩阵

不可行的一行由 XIX 直接得到。以下假设可行。在 $q>0$ 的一份上，XIX (3) 把实际读数变成
$$
                    f,Df,\ldots,D^qf,\qquad f\in K'
$$
乘一张固定可逆下三角矩阵。以其逆作用于目标，单独位于顶槽的 $v_{q,l}$ 只乘一个 $K^\times$ 因子，记结果为 $y_{q,l}$。$W_j$ 与 $t_j$ 不变。于是 $s$ 份读数的系数向量 $c=(c_1,\ldots,c_s)$ 必须且只须满足以下条件，若有自由的非零 $q=0$ 输出，还须 $c$ 非零。

对每枚 $q>0$ 的所需坐标 $y=y_{q,l}$，均有一列 $f\in (K')^s$ 使
$$
             c D^if=0\quad (0\le i<q),\qquad c D^q f=y .           \tag{2}
$$
每行在所有分量的联合输入都是可行的，因为 XIX 的各块独立，XVII 实现整个有限段像。

## 三　下界

取 $c_\nu$ 的 $K'$ 张成的一组基，记为行 $u=(u_1,\ldots,u_r)$。写
$$
             c=uB,\qquad y=uY,\qquad
              B\in (K')^{r\times s},\quad Y\in(K')^r .
$$
这里 $y$ 确在该张成内，由 (2) 可知。只微分 $B,f$，不微分 $u$。由 $u$ 的独立性，(2) 等价于
$$
       (D^i B) f=0\quad(0\le i<q),\qquad (D^q B)f=(-1)^qY.         \tag{3}
$$
确实在 $B D^jf=0$ 的低阶条件下，多次用乘法法则即有 $(D^iB)D^jf=(-1)^iBD^{i+j}f$ 对 $i+j\le q$ 成立。反向同理。

令 $L_j$ 为 $B,DB,\ldots,D^jB$ 的行空间之和，$L_{-1}=0$。考虑
$$
    U_j=\{a\in(K')^{1\times r}\mid aD^jB\in L_{j-1}\}.
$$
微分一次，$(Da)D^jB\in L_j$，故 $U_j\subseteq U_{j+1}$。由 (3)，$U_q$ 消去该 $q$ 的每一列 $Y$。于是 $U_j$ 消去每个 $q\ge\max(1,j)$ 的 $Y$。这些列的秩恰为 $t_j$，从而
$$
    \dim L_j-\dim L_{j-1}=r-\dim U_j\ge t_j,\qquad
    s\ge \dim L_p\ge\sum_{j=0}^p t_j.
$$

## 四　同时取等

给 $W_1\supseteq W_2\supseteq\cdots\supseteq W_p$ 选一组适配基 $u_a$。记 $b_a=\max\{j:u_a\in W_j\}$。让这枚基向量提供 $b_a+1$ 个复系数
$$
                  u_a,\ u_a t,\ \ldots,\ u_a t^{b_a}.
$$
合并全部即得 $c=uB$，份数正是 $\sum_{j=0}^p t_j$。每行 $B$ 占一段独立列，内容为 $1,t,\ldots,t^{b_a}$。

在给定 $q$ 的 (3) 中，$b_a<q$ 的行上相应 $Y_a=0$，该段全取零。其余各行只需用前 $q+1$ 列。矩阵 $(D^i t^j)_{0\le i,j\le q}$ 为上三角，对角线是阶乘，在 $K'$ 上可逆，故可求出要求的 $f$。这对所有坐标同时成立，所用复系数始终同一批。$q=0$ 输出可放进任一非零系数的份中。若其余块全零且只需这一份，直接取 $c=1$。得到 (1)。

这里的份数是按**固定读数映射**计价。若允许在投影时另配任意多个复泛函，或额外增加参数因子而不计价，不能直接套用 (1)。
