# L08f：连续指数 $2\le K\le3$ 的调和分摊与整数证书

将 [L08d](L08d-harmonic-allocation.md) 的标量输入从 $K=3$ 扩展到 $2\le K\le3$，用于 [L08g](L08g-resolvent-orthogonal.md)。并非逐指数扫描：唯一的有限代数检验是对十二个**固定整数多项式**作正系数变换；见同目录 [check_l08f.py](check_l08f.py)。经典推导及精确整数证书，未 Lean，不主张首创。

## 1. 命题

固定 $A\in[\delta,1/\delta]$，$0<\delta\le1$，$2\le K\le3$，$t=K+1$。记
$$
 g(x)=G_K(x)=\frac{x^K-1}{x-1}
       =K\int_0^1(1-v+v x)^{K-1}\,dv \quad(x\ge0)
$$
（$x=1$ 取连续值）。有限列分两组 $E,G$，质量 $\rho_j>0$、参数 $z_j>0$ 满足
$$
 \sum_j\rho_j=1,\quad
 \sum_E\rho_j/z_j\le(1+\epsilon)/(A g(A)),\qquad
 \sum_G\rho_j/z_j\le(1+\epsilon)/(A^{-1}g(A^{-1})).
$$
存在 $\epsilon_*,c_*>0$，当 $0\le\epsilon\le\epsilon_*$ 时可选 $r_j$，令
$$
 \theta_j=\frac{z_j-r_j}{1+z_j},\qquad
 \Phi_j(x,y)=(\theta_j x^t+(1-\theta_j)y^t)^{1/t},\quad
 d_j(x,y)=(1+z_j)\Phi_j(x,y)-z_jx .
$$
则对所有 $x,y\ge0$，
$$
 \begin{aligned}
 &0\le r_j\lesssim\min(z_j,1),\quad z_j-r_j\gtrsim z_j,\quad
 d_j(x,y)\gtrsim y+\min(z_j^{1/t},1)x,\\
 &\sum_E \rho_j \frac{y^K}{d_j(x,y)}
        +\sum_G\rho_j \frac{x^K}{d_j(y,x)}
 \ \le\ \frac{y^{K-1}g(Ax/y)}{g(A)}-c_*(x-y)^2(x+y)^{K-3},\tag{1}\\
 &\sum_E \rho_j r_j+\sum_G \rho_j(K-1-r_j)=A g'(A)/g(A).
 \end{aligned}
$$
右侧首项在 $y=0$ 由连续性定义；双零时各加权量均为零。所有常数可以只依赖 $\delta$。总质量有统一正下界的一批列满足 $z_j\gtrsim1$。另写 $J_j=d_j+r_j x-(1+r_j)y$，则
$$
 0\le J_j\lesssim d_j,\qquad
 J_j y^K/d_j^2+y^{K-1}(1-y/d_j)^2\lesssim(x-y)^2(x+y)^{K-3}.\tag{2}
$$

## 2. 连续指数的曲率问题

用另一个变量 $s\in[0,1]$、$a=1-s,\ b=s A>0,\ B=a+b$。对 $c>-1/2$，设 $p_0=1+2c$，
$$
 h(u)=c+g(a+u),\qquad f_p(u)=\left(u+\frac{p}{h(u)}\right)^t .
$$
要证明可统一取 $\eta\in(0,1/4)$，使 $p=p_0/(1-\eta)$ 时，在 $u=b$ 关于 $u^t$ 的切线严格上覆其余点、切点二阶导严格负，斜率大于一。和 L08d 一样，对 $u^t$ 求二阶导，其符号与下式相反：
$$
 \mathcal P=K(h^2-pg')(h+u g')-u(uh+p)(2(g')^2-hg''),\qquad x=a+u,\quad h=c+g(x).\tag{3}
$$

先令 $p=p_0$。写 $d=K-2\in[0,1]$（本节不用于标量行长），对 $x>0$ 令
$$
 f=G_d(x),\qquad z=-x f'(x),\qquad
 g=1+x+x^2 f,\qquad
 g'=1+(2f-z)x,\qquad g''\ge2f-4z.
$$
当 $d=0$ 用 $f=0$。由 $f=d\int_0^1(1-v+v x)^{d-1}dv$，$f$ 减且凸，$0\le f\le1$，$z\ge0$，最后一个估计丢掉非负的 $x^2 f''$。又 $f=x^{d-1}G_d(1/x)$，$1-f=x^d G_{1-d}(x)$，故
$$
             z\le(1-d) f,\qquad z\le d(1-f).\tag{4}
$$
由 $g'\le1+2xf\le1+2x\le2g-1$（$x>0$ 时至少一个不等号严格），得
$h^2-p_0g'=[c-(g'-g)]^2+g'(2g-1-g')>0$。
若 (3) 最后括号非正则已经完成；否则固定 $x,c$，$\mathcal P/(h+u g')$ 随 $u\ge0$ 递减，只须看 $u=x$。此时下界为
$$
 \mathcal P_0=(2+d)(h^2-p_0g')(h+xg')
      -x(xh+p_0)\,[2(g')^2-h(2f-4z)].\tag{5}
$$
下一节给出 $\mathcal P_0\ge x^2$。在 $x=0$ 取 $u=0$，(3) 的连续值为 $K c^2(c+1)$；$g''$ 在 $x\downarrow0$ 有一致界，因为 $x^2 f''\le(1-d)(2-d)f$ 可由同一积分得到，且 $g'\to1$ 一致。

## 3. 式 (5) 的有限整数验证

因为 (5) 对 $z$ 凹（两二次项的系数均非正），只需验以下较大区间的两个端点。取 $y\in[0,1]$，$e\in\{0,1\}$：
$$
 \begin{array}{c|c|c}
 \text{范围}& f&z\\ \hline
 0<x\le1 &1-(1-d)(x+(1-x)y)& e\,d(1-f)\\
 x\ge1 &d y & e\,(1-d)f
 \end{array}
$$
表的覆盖性来自 (4) 及 $x\le1$ 时 $d\le f$、$1-f=x^dG_{1-d}(x)\ge (1-d)x$，$x\ge1$ 时 $0\le f\le d$。另取以下三种 $c$ 的表示：
$$
 c=-r/2,\ 0\le r\le1;\qquad
 c=x r,\ 0\le r\le1;\qquad
 c=x r,\ 1\le r<\infty .
$$
这覆盖 $c\ge-1/2$。两行、两个端点、三种表示给十二个多项式 $8(\mathcal P_0-x^2)$，变量顺序 $(x,d,y,r)$。具体以 $H=2h$，展开式为
$$
 (2+d)(H^2-4p_0g')(H+2xg')
 -4x(xH+2p_0)[2(g')^2-H(f-2z)]-8x^2 .
$$
取逐变量次数上界 $(9,5,3,3)$ 或 $(6,5,3,3)$（表的第一、二行）。对 $[0,1]$ 变量换成 $v/(1+v)$ 并乘 $(1+v)^n$，对 $[1,\infty)$ 变量换成 $1+v$，$n$ 为该变量次数上界。即每个单项式的 $j$ 次幂分别变成
$$
 \sum_{i=j}^n\binom{n-j}{i-j}v^i,\qquad
 \sum_{i=0}^j\binom ji v^i .
$$
经替换全部系数非负。精确复核命令：在仓库根目录运行
```
python3 -I MI01/check_l08f.py
```
程序只用标准库整数，对十二个数组逐系数验证；总计 $9792$ 个系数，$7810$ 个严格正，$1982$ 个零。故在正交锥上为非负值，有限端点由连续性补齐。这个检查对所有连续参数同时生效，不是取浮点近似或采样指数。

## 4. 统一提高切线参数

式 (3) 在 $p=p_0$ 时除 $x=c=0$ 外严格正。对 $p=p_0/(1-\eta)$、$0\le\eta\le1/2$，当 $x\to\infty$，均匀有 $g\sim x^{K-1}$、$xg'/g=K-1+o(1)$、$x^2 g''/g=(K-1)(K-2)+o(1)$；这是对 $(x^K-1)/(x-1)$ 直接微分。用 $u=x+O(1),\ p=O(h)$ 并写 $v=g/h$，有
$$
 \mathcal P/h^3=K+2(K-1)^2v(1-v)+o(1).
$$
因 $0\le v\le1+o(1)$，右端一致严格正。若 $x$ 有界而 $c\to\infty$，上式左端趋于 $K$（含 $g',g''$ 的其余项均 $O(h^{-1})$）。故如 L08d §2，选 $0<\xi<\min(1/4,\delta/4)$，在 $x\ge\xi$ 或 $|c|\ge\xi$ 的部分由紧性统一保持 (3) 严格正。唯一未包括的情形 $a<\xi,\ |c|<\xi,\ 0\le u<\xi$ 与切点 $b\ge(1-\xi)\delta>2\xi$ 严格分离，在其闭包上用 $\eta=0$ 时严格切线差的紧性保持即可。斜率大于一由切点后严格凹且极限斜率一得到。

## 5. 完成列分摊

重述必要细节以说明非整数幂无额外假设。写 $H_c(w)=h(bw)/h(b)$，
$z=b(g(B)+c)/p,\ r=b g'(B)/(g(B)+c)$。将 §4 的切线乘 $(h(b)/p)^t$ 得
$$
 (zw+1/H_c(w))^t\le(1+z)^K[(z-r)w^t+1+r],
 \qquad r<z[1-(z/(1+z))^K].\tag{6}
$$
于是 $1/d_j(w,1)\le H_c(w)$ 对应于该 $z,r$ 成立。固定 $r$ 增大 $z$ 仍成立，因为分母对 $z$ 的导数为
$(K/t)\Phi+x^t/(t\Phi^K)-x\ge0$，来自 Young。

令 $\mu=\sum_E\rho_j$。唯一选 $s\in[0,1]$ 使 $\mu=s g(1-s+s A)/g(A)$，这是将 $g(A)$ 的积分切在 $s$。令 $a=1-s,b=s A,B=a+b$，$D_E(w)=g(a+bw)/g(B)$；$D_G$ 用 $1-s,A^{-1}$ 代 $s,A$。同一积分给
$$
             g(Aw)/g(A)=\mu D_E(w)+(1-\mu)w^{K-1}D_G(1/w).
$$
对非空 $E$ 组置 $g_0=g(B),\ z_*=b g_0=\mu A g(A)$，定义
$$
 \lambda'_j=\max(0,(2g_0-(1-\eta)z_*/z_j)/(2g_0-1)),\quad
 M=\sum_E \rho_j\lambda'_j/\mu,\quad \lambda_j=\lambda'_j/M,\quad
 r_j=\lambda_j b g'(B)/g_0 .
$$
取 $\epsilon_*\le\eta/2$，则 $M\ge1+c_1$，其中 $c_1>0$ 一致；且 $\lambda'_j\le2$。当 $\lambda_j>0$，令 $c=g_0(1-\lambda_j)/\lambda_j\ge-1/2+c_1/2$，则 $z_j\ge(1-\eta)b(g_0+c)/(1+2c)$，由 (6) 得
$$
  1/d_j(w,1)\le1+\lambda_j(D_E(w)-1).
$$
$\lambda_j=0$ 时由算术均值也成立。另一组按交换规则同样处理，分组平均即得 (1) 不含严格余项的版本。因对 $\lambda'_j$ 也可用 (6)，
$r_j\le z_j[1-(z_j/(1+z_j))^K]/(1+c_1)$。故 $d_j(x,0)\gtrsim \min(z_j^{1/t},1)x$，结合 $d_j(x,y)\ge(1+r_j)y-r_j x$ 得分母下界。$K\in[2,3]$ 上两端尺度一致。

质量至少 $1/2$ 的一组有 $b\gtrsim1$，其中 $\lambda_j\ge1/2$ 的质量至少 $1/6$，且 $c$ 在 $(-1/2,\infty)$ 内的紧集，初始 $z$ 在正紧集。由 (6) 切点严格二阶、其余点严格和无穷端严格首项，得
$$
 1+\lambda_j(D_E(w)-1)-1/d_j(w,1)
                  \gtrsim(w-1)^2(w+1)^{K-3}
$$
（大组为 $G$ 时交换）。此估计在 $w\leftrightarrow1/w$ 后乘 $w^{K-1}$ 保持。恢复齐次即 (1)，在 $x=y=1$ 求导给质量恒等式。最后 (2) 由 $0\le J_j\lesssim d_j$、轴外 $x\asymp y$ 时
$$
 \partial_x^2 d_j=K(1+z_j)\theta_j(1-\theta_j)x^{t-2}y^t/\Phi_j^{2t-1}\lesssim1/y
$$
和 $x=y$ 时 $d_j=y,\ \partial_x d_j=-r_j$ 直接给出；其余区域用 $d_j\gtrsim y$。证毕。

