# 十二份纯点贡献恰好抵消提取系数的雅可比

沿[第三十一份](./31-laurent.md)。沿用 $a=s(s+1),\, b=s+1$，以 $E_t=t\,d/dt$ 表示形式变量 t 的 Euler 导子。本篇证明上一份的全次数公式。

## 一　纯点项在第二个坐标中为线性式加对数

我们要证
$$
 \boxed{\quad C=-(1+1/a)Y-\log M,\qquad
           Y=-a\sum_jL_jv_j,\quad M=1+a\sum_j jL_jv_j.\quad}       \tag{1}
$$
约去 a 后在 $s=0$ 初值为 $\sum_j P_j$。由上一份式 (5)、(10)，只须检查
$$
         \mathcal D C=
                 -12a\sum_{i,j\ge1}\frac{ij}{i+j}L_i L_j v_{i+j}.  \tag{2}
$$
将给出一个直接核验。

对 $\eta=y(1-y)^s$ 及 $L=\sum_j L_j\eta^j$，由上一份式 (8) 的反演，
$$
 L=\frac{y}{1-by},\qquad E_\eta L=L(1+sL)(1+bL),\qquad
 \sum_j h_j(w)\eta^j=1-\frac{1-y}{1-by}\frac{w}{w-y}.              \tag{3}
$$
最后一式可将上一份 $-\log(1-y/w)+\log(y/\eta)$ 取负再作用 $E_\eta$ 得到。特别地，在 $w_*=1/b$ 有
$$
\begin{aligned}
 \sum_j h_j(w_*)\eta^j&=-(2s+1)L-aL^2,\\
 \sum_j h'_j(w_*)\eta^j&=b^2 E_\eta L,\\
 \sum_j h''_j(w_*)\eta^j&=-2b^3(1+bL)E_\eta L.
\end{aligned}                                                       \tag{4}
$$
故 $M=1+s w_* H'(w_*)$，仍记 $H=\sum v_j h_j$。

## 二　保持初始坐标不动时的导数

设 $\dot{w}$ 是固定全部 $p_j$ 及 $\xi$ 时的导数。$P_j$、$v_j$、Y 等不依赖谱参数，故它们的导数仍为 $\mathcal D$。由上一份
$$
       \xi=w\exp(sH(w)-Y),\qquad
       -\log(1-w)+H(w)=-\log(1-\xi)-p(\xi)
$$
先得 H 的全导数为 $-\dot w/(1-w)$，再得
$$
            \dot w = V(w)=\frac{w(1-w)}{1-bw}\big(\mathcal D Y-H(w)\big).
                                                                    \tag{5}
$$
从 $\xi=w\exp(sH-Y)$ 直接求逆，按点权截断时 $\dot w$ 在 w 的非零有限点处没有极点，因为 $\partial_w\xi$ 模点变量为一。因此 (5) 分子在 $w_*$ 必为零，得
$$
                           \mathcal D Y=H(w_*).                     \tag{6}
$$
这个比较可在 $\mathbb Q(s)$ 上做。

记 $M(w)=1+swH'(w)=w\partial_w\log\xi$。对 $\partial_w\xi=M(w)\xi/w$ 沿 $V(w)$ 求导。因 $\xi$ 沿此方向不变，$\partial_w\xi$ 的对数导数为 $-V'(w)$。改在 $w_*$ 取值时，故有
$$
 \mathcal D\log M
    =-V'(w_*)+V(w_*)/w_*+
                     (w_*'-V(w_*))\, M'(w_*)/M .
$$
这里 $w_*'= -w_*^2$，(5)、(6) 给
$$
 V(w_*)=w_*^2(1-w_*)H'(w_*),\qquad
             w_*'-V(w_*)=-w_*^2 M,
$$
$$
 V'(w_*)=w_*(1-2w_*)H'(w_*)+
                      \tfrac12 w_*^2(1-w_*)H''(w_*).
$$
代回得
$$
  \mathcal D\log M=(1-s)w_*^2 H'(w_*)-
                            \tfrac32(1-w_*)w_*^2H''(w_*).            \tag{7}
$$

由 (6)、(7) 知 (1) 右边的导数只是 $v_j$ 的线性组合。把每个 $v_j$ 暂换成 $\eta^j$ 以同时读取全部系数，由 (4) 得这份线性组合的系数级数为
$$
\begin{aligned}
 &(2s+1)L+(1+a)L^2-(2s+1+3aL)E_\eta L\\
 &\hspace{12mm}=-12a\left(\frac{L^2}{2}+
                       (2s+1)\frac{L^3}{3}+a\frac{L^4}{4}\right).
\end{aligned}
$$
用 $E_\eta L=L+(2s+1)L^2+aL^3$ 可见括号的 Euler 导数为 $(E_\eta L)^2$，常数为零。因此恰得到 (2)。这就证完 (1)。

## 三　按最终权一次取系数

先定下 U 和 X 的一个单项式，设其权为 d。改用 v 作变量，由上一份 (9)、(10) 得
$$
\begin{aligned}
 &\left[\exp\left(\sum_i U_i\mathcal J_i+
                         \tfrac12\sum_{i,j}\mathcal B_{ij}X_iX_j\right)
                         \right]_{\text{该单项式}}\\
 &\quad=e^{dY}
    \left[\exp\left(\sum_i \frac{L_i}{i^2}U_i
       +\sum_{i,j} B_{ij}\left(\frac12 X_iX_j-\frac ji U_i v_j\right)
                           \right)\right]_{\text{该单项式}}.
\end{aligned}
$$
再取 $P^\gamma$ 的系数，设 $n=d+\sum j\gamma_j$。用多元形式留数换元 $P_j=v_j e^{-jY}$。此时只需下标不超过 n 的变量，且
$$
 \det\left(\frac{\partial\log P_i}{\partial\log v_j}\right)
      =\det\left(\delta_{ij}+i\,a L_jv_j\right)=M .
$$
第一步可以直接用形式微分验证。常数项留数对任一非平凡 Laurent 单项式乘 $\prod dP_j/P_j$ 为零，因为这是恰当微分，换元后仍然如此。常数项一乘同一份对数微分时，新雅可比的常数项为一，故换元保持留数。

系数提取还给出 $e^{(n-d)Y}$。于是这次换元的额外因子，连同上节的 $e^C$ 和刚才的 $e^{dY}$，合计恰为
$$
             M e^{nY+C}
               =\exp\left((1-(n-1)a)\sum_j L_j v_j\right).
$$
至此把所有 $v_j$ 的名字换回 $P_j$ 就是[第三十一份式 (1)](./31-laurent.md)。每个系数均为 s 的多项式，故 s 的特殊值也成立。

本证明中，二十二枚二次方向在合并的二阶导数中贡献十一，再加单位与点的混合导数才有十二。这正好是第二节线性组合需要的系数。这个维数条件在完整公式中不能随意改动。
