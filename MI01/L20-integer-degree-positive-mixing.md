# L20：低指有限伸缩的整数次正混合，含半幂与三分幂

**范围。** 设 $k\ge2$ 是整数，$0<d<1,\ m=k+d$。对 $j>0$ 设
$$
 g_j(x)=\frac{x^m(j^{-2d}-x^{-d})}{x^m-j^{2m}},\qquad x\ge0 ,
$$
合流取连续值，$g_j(0)=0$。以下给出对所有 $j$ 共用的正割线测度及分母，分别处理 $d\le1/2$ 和 $d\ge1/2$。应用为下界曲率指数 $q>k,\ p=2q/(q+1),\ d=k/q$ 的可用 $k$ 次齐次伸缩势。特别 $k=2,\ q>4$ 和 $k=3,\ 4<q\le6$ 分属两种情形。受 [U63 §2](U63-cancelled-mass-half-power.md) 上界质量相消启发；[L19a §1](L19a-uniform-low-row.md) 是 $k=2,\ 1/2\le d\le2/3$ 一侧的情形。经典证明，无数值采样，未 Lean。**正混合本身不保证各个有理核的配对条件，也不证明新的完整指数区间。**

## 1. 去掉前 $k-1$ 个极点

置
$$
 C_i=2\cos(i\pi/m),\quad P_\ell(s)=\prod_{i=1}^{\ell}(s-C_i),\qquad
 \Phi(2\cosh u)=\frac{\sinh(du)}{\sinh(mu)} .
$$
有 $2>C_1>\cdots>C_k>-2$，且 $C_k<0$。写 $x=z^2>0,\ s=z/j+j/z$，直接得
$$
                   g_j(z^2)=j^{k-2m}z^k\Phi(s).                         \tag{1}
$$

取主支 $u=\operatorname{arcosh}(s/2)$。偶商经 $u=0$ 可去，且 $s\in(-2,2)$ 的上、下边值来自相反的 $u$，在非极点解析延拓相同。$|\Im u|<\pi$ 内的非零分母零点只有 $u=\pm i\,i_0\pi/m$（此处 $i=\sqrt{-1},\ 1\le i_0\le k$），故仅得实极点 $C_{i_0}$，留数
$$
 R_{i_0}=\frac{2(-1)^{i_0+1}}m
 \sin(i_0\pi/m)\sin(d\,i_0\pi/m) .
$$
两正弦均严格正。因而 $N=P_{k-1}\Phi$ 在开割平面只余 $C_k$，留数
$$
                     \rho=P_{k-1}(C_k) R_k>0.
$$
$\mathcal B=P_k\Phi$ 没有极点。

在割线上侧 $s=-\chi+i0,\ \chi=2\cosh v,\ v>0$，有 $u=v+i\pi$，
$$
 \Im\Phi(-\chi+i0)
     =\frac{(-1)^k\sin(d\pi)\cos(d\pi)\sinh(kv)}
                 {|\sinh(m(v+i\pi))|^2}.                              \tag{2}
$$
故 $\Im N$ 的符号是 $-\operatorname{sgn}\cos(d\pi)$，$\Im\mathcal B$ 的符号是 $\operatorname{sgn}\cos(d\pi)$。在 $\chi=2$ 附近两虚部均为 $O(\sqrt{\chi-2})$，因 $\sin(m\pi)\ne0$。在 $\chi\to\infty$ 分别是 $O(\chi^{-1-2d})$、$O(\chi^{-2d})$，由 (2) 直接得出。复无穷端 $e^u\sim s$，写
$$
 \Phi=e^{-ku}(1-e^{-2du})/(1-e^{-2mu})
$$
即得 $s N(s)\to1,\ \mathcal B(s)-1=O(|s|^{-\min(1,2d)})$，在割线两侧亦一致。以上界足以在割线 Cauchy 公式中去掉小圆与无穷大圆，无需把发散的质量分开计算。

## 2. 两个正表示及共同变量

记
$$
 D_{\ell,j}(z)=\prod_{i=1}^{\ell}(z^2-C_i jz+j^2).
$$
所有这些因子在 $z\ge0$ 严格正。

**若 $0<d\le1/2$**，取
$$
 d\mu(\chi)=\rho\,\delta_{-C_k}
       -\frac1\pi {\bf1}_{\chi>2}\Im N(-\chi+i0)\,d\chi .
$$
这是非负有限测度，支于 $\{-C_k\}\cup[2,\infty)$。由 §1 对 $N$ 减去极点取 Cauchy 积分，再乘以 $s$ 令 $s\to+\infty$，得
$$
 N(s)=\int\frac{d\mu(\chi)}{s+\chi},\qquad
 \int d\mu=1 .
$$
于是
$$
 \boxed{\displaystyle
 g_j(z^2)=j^{-2d}\!\int
 \frac{z^{2k}}{D_{k-1,j}(z)(z^2+\chi j z+j^2)}\,d\mu(\chi).}         \tag{3}
$$
特别 $k=2$ 时 $C=C_1=2\cos(\pi/m)>0,\ -C_2=2-C^2$，两个因子是 $z^2-C jz+j^2$ 和 $z^2+\chi jz+j^2$。如直接对未消极点的 $\Phi$ 取割线，此时 $C_2$ 留数和割线密度非正，不能错误地各自作为正质量；先乘 $s-C_1$ 正是用掉这一步抵消。另一等价工具是 $1/N$ 在 $s\ge2$ 凹：由 Cauchy 得 $N N''\ge 2(N')^2$。故其任一切线均为正上界，倒数可作保值保导的有理下界。

**若 $1/2\le d<1$**，取
$$
 d\nu(\chi)=-\pi^{-1}{\bf1}_{\chi>2}\Im\mathcal B(-\chi+i0)\,d\chi .
$$
这是非负有限测度：$2d>1$ 时由衰减；$2d=1$ 时密度恒零。对 $\mathcal B-1$ 取 Cauchy 积分得
$$
 \mathcal B(s)=1+\int_{2}^{\infty}\frac{d\nu(\chi)}{s+\chi},\quad
 \boxed{\displaystyle
 g_j(z^2)=j^{-2d}\frac{z^{2k}}{D_{k,j}(z)}
           \left[1+\int_2^\infty\frac{jz}{z^2+\chi jz+j^2}\,d\nu(\chi)\right].}       \tag{4}
$$
此时 $\mathcal B$ 凸，可取切线下界。$d=1/2$ 时 (3) 中 $\mu=\delta_{-C_k}$，与 (4) 相同。

两式测度均独立于 $j$。对固定 $j>0$ 及 $z$ 正紧，关于 $x=z^2$ 的任意固定有限阶导数均可穿过积分：唯一含 $\chi$ 的倒数因子及其导数为 $O((1+\chi)^{-1})$，可直接对 $s+\chi$ 求导见之。在零点用 (1) 或支配收敛取极限。故不同比例的 $j$ 可以共同使用同一 $\chi$，再对双节点变分值、导数及其线性组合逐核验证。

## 3. 与真实极值的联系

仍以 [L18b §1](L18b-lower-open-window.md) 的 $W,H$ 表示归一化严格下界最坏点的幂，取一般 $q>k$。记 $s_0=q/(q+1)$，则 $m s_0=k$。令 $Y=W^{q/k},\ Y_0=H^{q/k}$，同尺度归一使 $Y_0$ 的谱为 $1,r=t^2$，所选行在 $1$ 的权为 $\omega\in(0,1)$。对任意 $\rho>0,\ D_\rho=\sqrt\rho P+I-P$，仍有
$$
 \operatorname{tr}(D_\rho Y^m D_\rho)^{s_0}
   \ge \operatorname{tr}(D_\rho Y_0^m D_\rho)^{s_0},\qquad
 \operatorname{tr}P Y^k=\operatorname{tr}P Y_0^k .
$$
前式为全局极值，后式取 $\rho=1$ 的导数（可在 $Y^{m/2}D_\rho^2Y^{m/2}$ 的固定支撑上取）。如 [L18 §2](L18-paired-lower.md) 以 $x^m/(\xi+x^m)$ 为积分核，$c=\rho-1$，由 $ck-\log(1+ck)$ 的凸性、对角 Jensen 和积分表示（此处 $k$ 在该标量函数中仅指核平均）得：在任一行的任意正交谱测量下，各向量分布的此势之和不大于标量参考；势关于概率凸，谱变量 $k$ 次齐次。令 $\kappa=2m$，当
$$
 L>1>y>t\quad\text{或}\quad 1>L>t>y>0,\qquad
 \rho=L^\kappa y^\kappa/t^\kappa,\qquad
 \omega=\frac{t^\kappa(L^\kappa-1)(1-y^\kappa)}
              {(1-t^\kappa)(L^\kappa y^\kappa-t^\kappa)}
$$
时，按两个简单分式及积分给出同一正比例下的变分
$$
 F=|(L^\kappa-1)(L^\kappa-t^\kappa)|g_L
             +|(1-y^\kappa)(y^\kappa-t^\kappa)|g_y .
$$
因 $m(s_0-1)=-d$，每个分式的积分恰为 $g_j$ 的同一正倍数，与 $j$ 无关。对 $R=(x/j^2)^m$，直接求导得 $g_j'(x)/x^{k-1}$ 为正常数乘
$$
                   \frac{k+dR-mR^{d/m}}{(R-1)^2}.
$$
这是 $-mR^{d/m}$ 在 $1$ 处一阶 Taylor 余量除以 $(R-1)^2$，二阶导数严格正且严格递减，故 $F'(r)>r^{k-1}F'(1)$。

以上只给可用变分和有理下界；单个核不必对应可用势。对 $k=2$ 尚需 [L18 §3](L18-paired-lower.md) 的移位、差商与全谱非负；对 $k=3$ 即使半幂已比较，仍须三次支撑或别的独立论证。
