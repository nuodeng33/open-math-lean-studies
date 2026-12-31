# 非约化完全交的独立复核 V　少于一半方程也能确定实际几何支撑

**工作手证。** 这里把 III 的构造放回无支撑指数复形，并在射影线上沿纤维积分。这样可以放开正则列的长度。与 III、IV 一样，只求出输入假设下的实际支撑，不预设这些假设对所有霍奇类都成立。

## 一　任意长度的判据

记 $N=2m$，$m\ge2$，$n=m-1$，$X=V_{\mathbb P}(F)\subset \mathbb P^{N-1}$ 光滑，$d=\deg F\ge3$，$s=m(d-2)$。沿用 III 的原始有理 $(n,n)$ 类 $\lambda$ 及真实周期 $M_r$。取长度 $1\le c\le m$ 的齐次正则列 $Q_i$，次数 $1\le a_i<d$，令
$$
 \begin{gathered}
  J=(Q_1,\ldots,Q_c),\quad a_*=\max a_i,\quad \delta=\sum(a_i-1),\\
  Z=V_{\mathbb P}(J),\quad W=V_{\mathbb A}(J),\quad
  B=X\cap Z,\qquad
  R_c=1+\left\lfloor\frac{\delta+(m-c)(d-2)}{d-a_*}\right\rfloor .
 \end{gathered}
$$
假定
$$
                    M_r(J^{r+1})=0\qquad(0\le r\le R_c).
 \tag{1}
$$
则存在 $a\in\mathbb Q$，使得
$$
          (\lambda-a h^n)|_{X\setminus B}=0.
 \tag{2}
$$
$h$ 是超平面类。在 $s\ge d$ 时反向也成立。这里 $B$ 若为空或太小，相应支撑空间按零处理。

从而 $c=m$ 时取回 III。**$c=m-1$ 时已能构造原类的有理代数循环**。这一次允许有整块 $m$ 维射影分量在 $X$ 内，对它们只须用解消上的 $(1,1)$ 定理。若无分量落入 $X$，则只用 $B$ 的 $(m-1)$ 维分量即可。更一般的几何范围及反向见 VII。

## 二　任意余维的两次 Čech 下降

令 $b=N-c$。选 $b$ 个一般梯度方向 $g_1,\ldots,g_b$ 在 $Z$ 上无公共零点。III 的 (2) 不变，只将 $C$ 的次数改为 $c$，$g$ 上同调集中次数改为 $b$。利用同一套记号 $\partial$ 为普通微分，$\theta=dF\wedge$。先按 III 的 (4) 同时下降各层 $r$，现在取
$$
       \xi_r^k\in\mathcal C_g^k(C_r\otimes\Omega_S^{b-k}),\quad
       \mathrm{wt}(\xi_r^k)=(m-c-k-r)d,\qquad b\ge k\ge0 .
$$
顶端仍是 $\mu_r$，权为 $-(m+r)d$。故底端 $\alpha_r=\xi_r^0$ 满足
$$
       \theta\alpha_r+\partial\alpha_{r-1}=0,\quad
       \mathrm{wt}(\alpha_r)=(m-c-r)d .
$$
$C_r\otimes\Omega_S^b$ 的最低权至少 $b-\sum_i a_i-r a_*=2(m-c)-\delta-r a_*$。由 $R_c(d-a_*)>\delta+(m-c)(d-2)$ 得 $\alpha_{R_c}=0$，所以所有 $\alpha_r$ 的有限和闭。

再选 $\beta_r^c\in\mathcal C_Q^c(\Omega_S^{N-c})$ 表示 $\alpha_r$，权同前，$r\ge R_c$ 时取零。以 $k=c,\ldots,1$ 递减，同时解
$$
 \check\delta_Q\beta_r^{k-1}=\theta\beta_r^k+\partial\beta_{r-1}^k,\qquad
 \beta_r^k\in\mathcal C_Q^k(\Omega_S^{N-k}),\quad
 \mathrm{wt}(\beta_r^k)=(m-k-r)d .
 \tag{3}
$$
顶步可解由刚才的闭性，下去每步用 $H^k_J(S)=0$ 对 $k<c$。只需 $0\le r\le R_c-1+c-k$，范围外取零。所得多项式顶形式
$$
                     \omega=\sum_{r\ge0}\beta_r^0
$$
权依次为 $md,(m-1)d,\ldots$，非零项都要求正权。它在 $\mathbb A^N\setminus W$ 上的指数扭曲 de Rham 类为零。事实上将 (3) 对 $r$ 求和，所得正是 Čech 支撑总复形的一份余闭元。若总微分约定为 $\check\delta_Q+(-1)^k(\partial+\theta)$，给第 $k$ 项乘 $s_k=(-1)^{k+1}s_{k-1}$，$s_0=1$ 即可。忘掉支撑后的像为 $\omega$。

## 三　最高项对应原来的 $L$

写 $\beta_0^0=P_0\,dz_1\wedge\cdots\wedge dz_N$。有共同非零常数 $c_0$ 使
$$
             L(A)=c_0\,\operatorname{Res}_{\partial_1 F,\ldots,\partial_NF}(A P_0).
 \tag{4}
$$
给出比较以防止把两个无关的搭配误接。只在这一段取 $\theta$ 而不加 $\partial$。考虑带 $W$ 支撑、带原点支撑和无支撑三份复形。忘掉原点支撑至 $W$，再忘到全空间，都是拟同构，因为各 $\theta$ 同调层都支撑在原点。用 $(Q,g)$ 的两层 Čech 算原点支撑时，先把 $Q$ 复形换成唯一同调行 $C[-c]$，只需在顶项对分式取商。这个替换与忘掉 $g$ 支撑的投影相容。再计算 $g$ 的 Čech 同调，唯一一行是 $D[-N]$，由标准的支撑复合识别为 $H^N_{\mathfrak m}(S)[-N]$。总次数 $N$ 处的这条边缘映射取的正是 $\mu_0$。III 的 $r=0$ 下降对应于忘掉 $g$ 支撑得到 $\alpha_0$，而 (3) 对 $r=0$ 正是忘掉 $Q$ 支撑至 $\beta_0^0$。

也可以一步用 $\partial_1F,\ldots,\partial_N F$ 作为计算原点支撑的参数系。在每个主开集上用 $\iota_{\partial_i}/(\partial_i F)$ 逐次解开 $\beta_0^0$，按外积有序指标取符号。若子集为 $i_1<\cdots<i_k$，相应项分母为 $\prod_j\partial_{i_j}F$，分子为逐次内乘 $\iota_{\partial_{i_k}}\cdots\iota_{\partial_{i_1}}\beta_0^0$，差一个依 $k$ 而定的号。用 $\theta\iota_{\partial_i}+\iota_{\partial_i}\theta=\partial_i F$ 直接检查差分。顶端分式就是 $\pm[P_0/\prod_i\partial_iF]$。两次计算的边缘映射自然，所以 (4) 成立。等价地，这里只用原点局部上同调的标准负幂迹与 Grothendieck 留数的识别。

由 [Carlson–Griffiths 的配对与 Jacobian 环的乘法，见 Villaflor Loyola §4](https://arxiv.org/pdf/1812.03964)，(4) 给
$$
          \left(\operatorname{Res}_X\frac{P_0\Omega}{F^m}\right)^{n,n}
                     \in\mathbb C^\times\lambda
$$
当 $\lambda\ne0$。理由是相应的顶次迹在 $S/(\nabla F)$ 上相差非零因子，而所有 $A\in S_s$ 的留数在中间 Hodge 分量张成全部原始空间。极阶低于 $m$ 的项没有 $(n,n)$ 分量。下一页处理忘掉支撑后如何返回 $X\setminus B$。这个转换不能只用最高符号完成。
