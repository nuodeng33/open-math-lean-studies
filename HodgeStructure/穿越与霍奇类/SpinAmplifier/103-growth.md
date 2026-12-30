# 103　两张固定曲面上的可重复变换必须服从一条增长界

使用[第 102 份](./102-products.md)的几何输入。设主核 $\mathcal L$ 在两个方向都满足该稿第 4 节的要求，具体为普通零中心射影超全纯丛，两个方向的一般切片均简单。其扣中心每秩陈表写成
$$
            1-c_X p_X-c_Y p_Y-\Gamma_T+b p_Xp_Y .
$$
T 在正三面上为指定等距的 $\kappa$ 倍，$\kappa>0$，在负面无需保长。设 $c_X,c_Y>0$。定义
$$
       e=b-c_X c_Y,\quad U_X=2c_X+\nu_X,\quad
       U_Y=2c_Y+\nu_Y,\qquad U=\sqrt{U_X U_Y}.
$$
$\nu_D$ 为两侧任取的一条非零原始整方向的平方长度，约定同前。则
$$
   \boxed{\quad U^2+4e\ge0,\qquad
     |e|\le \kappa\frac{U+\sqrt{U^2+4e}}2 .\quad}                  \tag{1}
$$
特别
$$
                e\le \kappa^2+\kappa U .
$$
当 $2\kappa\le U$，另有 $e\ge\kappa^2-\kappa U$。

这是带固定辅助费用的必要界。用在大对称幂族时，该费用消失在最高次比较中，[第 104 份](./104-relative-trace.md)给出一条与选取的整原始方向无关的约束。没有假定主核代表导出等价。

## 一　从实际输入得到有限步链

从第 102 份第 5 节的真实初值开始，定 $z_0=\|p_0\|_-/m_0>0$。任给正整数 N，沿两侧交替应用该稿第 4 节。用 $D_i$ 表第 i 步输入面，$D_0=Y$，$D_{i+1}$ 是另一面。只要有限次，任意大的秩都可在其前一步选项作完后再取。每步回到普通稳定丛，新中心在下一被积面上恰为零。写 $a_D=c_D-1$，有
$$
 \begin{aligned}
 s_i &=w_i+a_{D_i}+1+\theta_i,\qquad \theta_i\le1+\nu_{D_i},\\
 w_{i+1}&=a_{D_{i+1}}+e/s_i,\qquad
 z_{i+1}=\frac{|e|}{\kappa s_i}\,z_i .
 \end{aligned}                                                        \tag{2}
$$
特别这里没有将被选的费用等同于各次的平均。

有统一下界 $s_i\ge c_{D_i}$。确实先选项中包含的任意大秩丛也足以令只张辅助等价核的积分没有零、二次上同调，即使删去主核也没有问题。此时被积面的总中心仍为零。该项的费用为 $\tau_i+\theta_i$，辅助固定切片的费用为一。曲面 Riemann–Roch 给出 $1-(\tau_i+\theta_i)\le0$。代入 $s_i=\tau_i+\theta_i+c_{D_i}-1$ 即是。故第二行给出 $w_i$ 的统一上界。按第 102 份 (4)，存在与 N 及所有中间选项无关的常数 B，使
$$
                             z_N\le B.
$$
同时 $s_0$ 也由固定初值和 $\theta_0$ 的上界控制。

## 二　未知的中间费用不会破坏增长估计

令 $F_0=1$，$F_i=s_0\cdots s_{i-1}>0$。若 $e=0$ 则 (1) 显然，以下设 $e\ne0$。由 (2)，对 $1\le i<N$ 有
$$
 F_{i+1}=(2c_{D_i}-1+\theta_i)F_i+e F_{i-1}
                       \le U_{D_i}F_i+e F_{i-1}.
$$
取 $d_0=1,\ d_{i+1}=d_i U_{D_i}/U$。因两面交替 $d_{i+1}=d_{i-1}$，这些 d 只取两个固定正值。写 $f_i=F_i/d_i$，得到
$$
          f_{i+1}\le U f_i+e f_{i-1},\qquad f_i>0,\qquad
          F_N\ge (z_0/B)(|e|/\kappa)^N .                         \tag{3}
$$

若 $e<0$ 且 $U^2+4e<0$，令 $\rho_i=f_i/f_{i-1}$。则
$$
 \rho_{i+1}-\rho_i\le U-\rho_i-|e|/\rho_i
                            \le U-2\sqrt{|e|}<0 .
$$
$\rho_1$ 有固定上界，对足够大的 N 无法保持正性。因此判别式非负。

设 $\lambda_\pm=(U\pm\sqrt{U^2+4e})/2$，$\lambda_+>0$。由 (3)
$$
 f_{i+1}-\lambda_-f_i
                \le \lambda_+(f_i-\lambda_-f_{i-1}).
$$
故有固定 $C>0$ 使左边至多 $C\lambda_+^i$，可用 $f_1$ 的统一上界及 $|\lambda_-|$ 的和。因 $\lambda_-\le\lambda_+$，再除 $\lambda_+^{i+1}$ 逐项相加，得到
$$
                  f_N\le (1+NC/\lambda_+)\lambda_+^N .
$$
比较 (3) 末式即有 $|e|/\kappa\le\lambda_+$，重根时也完全一样。

## 三　去掉根号

因 $e=\lambda_+(\lambda_+-U)$，上节说明 $|\lambda_+-U|\le\kappa$。函数 $x\mapsto x(x-U)$ 在 $[U/2,\infty)$ 上递增。用 $\lambda_+\le U+\kappa$ 得 $e\le\kappa^2+\kappa U$。若 $2\kappa\le U$，则 $U-\kappa\ge U/2$，还可用 $\lambda_+\ge U-\kappa$ 得所述下界。

因此，即使每一轮都重新选择稳定项，且使用的辅助秩没有统一上限，只要附加的点费用有共同上界，实际可重复的传递就要服从 (1)。证明用到的非零起点、每轮的同调集中、结果的简单性以及终点的有界性，分别由第 102 份提供。
