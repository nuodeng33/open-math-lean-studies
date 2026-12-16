# L19c：连续低指中段的仿射移位与双密度比较

**定理。** 沿用 [L19a](L19a-uniform-low-row.md) 的 $3\le q\le4$、$p=2q/(q+1)$ 及一行配对接口。若
$$
    7/40\le t\le2/5,\qquad 0<\omega<1,
$$
则无论选哪一行，都有可用势的变分 $f$ 满足
$$
     p_r>r p_1,\qquad q_f>0,\qquad \Pi_{f,a}(x)\ge0\quad(x\ge0),
     \qquad a=\frac{5+3t}{10}.                                      \tag{1}
$$
等价地，可在该谱段把两行配对时给任一行预留的 $5/8$ 压低到 $.5525$–$.62$。这里只是配对的一侧，另一行仍须相容；不是全低指结论。经典证明附[整数重放](check_l19c.py)，未 Lean。

## 1. 两个有理倾斜项只替换同一个纯幂

沿用 L19a 的 $d=2/q,\kappa=4+2d,\ k=2-d,\ h=1-A,\ z=\sqrt x$。按 L19a §1 的 $C=2\cos(\pi/(2+d))$，$h=C+C^2-1\in[0,44/125]$。我们使用稍紧界
$$
       h\le (109/50)(d-1/2).                                      \tag{2}
$$
在 $d=1/2$ 为等号。对导数
$h'=(1+2C)2\pi\sin(\pi/(2+d))/(2+d)^2$
用 $\pi\in(333/106,22/7)$，将 $d$ 按 $i/600,(i+1)/600$ 分片，余弦用参数下端、正弦用参数上端并分别以八次和五次交错 Taylor 上界；脚本的 <code>bounds</code> 逐段证明 $h'<109/50$。

置
$$
 b_1=1/4,\ b_2=5/4,\quad
 \beta=(2263+839h)/10^4,\quad c_1=h(357+1016h)/1000,\quad
 c_2=h(321+642h)/1000,
$$
$$
        Z(x)=z^3\left(\beta+\sum_{i=1}^2 c_i\frac{b_i}{z+b_i}\right),\qquad
        R(u)=\beta+\sum_{i=1}^2 c_i\frac{b_i^2}{u+b_i^2}.
$$
有 $Z(x)=\pi^{-1}\int_0^\infty \frac{x^2}{x+u}u^{-1/2}R(u)\,du$，由部分分式直接核验。对一切 $u\ge0$ 有
$$
             h R(u)+(109/50)\,u R'(u)\ge0.                         \tag{3}
$$
确切地，在 $h>0$ 时左边除以 $h$ 再乘 $10^4(16u+1)^2(16u+25)^2$，得到关于 $h,u$ 分别至多二、四次的多项式，由脚本 23 个非负系数叶核实；$h=0$ 直接成立。因而 $u^{-(d-1/2)}/R(u)$ 单调不增。由 L19a §2 的差商积分和同向单调协方差，
$$
       q_{x^k},q_Z>0,\qquad \Pi_{x^k,a}/q_{x^k}\ \ge\ \Pi_{Z,a}/q_Z. \tag{4}
$$
同一比较对任意正移位成立；这里无需每个倾斜项各自对应可用势。

## 2. 一次伸缩及正负分账

取 $L=211/200$，按 L19a (2) 选择 $t<y<1$。去掉正常数后的真实伸缩变分为 $\mathbb E(G_L+\rho G_y)$，$G$ 见 L19a (4)，且
$$
 0<\rho=\left(\frac yL\right)^4
       \frac{1-y^\kappa}{1-(t/L)^\kappa}\frac{1-(t/y)^\kappa}{L^\kappa-1}
 \le\bar\rho=\frac{y^5-t^5}{yL^4(L^5-1)} .
$$
这里 $1-y^\kappa\le1-(t/L)^\kappa$；$1-(t/y)^\kappa$ 不超过 $\kappa/5$ 倍相应五次差，而 $L^\kappa-1$ 不小于 $\kappa/5$ 倍相应五次差，均由幂凸性。

记 $\mathcal P(g)=(z^2+a)\Pi_{g,a}(z^2)/[(z-t)^2(z-1)^2]$，合流取连续值。选 $\mathcal Q=1/10$ 及
$$
\begin{aligned}
10^5 T={}&10+283h-709th\\
   &+(3947+1968h-2150t+5340th) z\\
   &+(960+192h+675t+3232th)z^2.
\end{aligned}
$$
三项系数在所给区间均正。对 L19a (6) 的 $A,B,M$ **独立闭盒**及 $U,z\ge0$，精确证书如下：
$$
 \begin{array}{ll}
 q_{G_L+Z}>\mathcal Q,\qquad&\mathcal P(G_L+Z)\ge T,\\
 \bar\rho q_{G_y}\ge-\mathcal Q,&\bar\rho\mathcal P(G_y)\ge-T .
 \end{array}                                                       \tag{5}
$$
故将 $\bar\rho$ 按比例缩到 $\rho$ 并取平均，再用 (4)，可取
$$
            f=\mathbb E(G_L+\rho G_y)+(q_Z/q_{x^k})x^k .
$$
这是正组合的真实变分，$p_r>rp_1$ 由 L19a §1 对原势的证明给出，绝非对每个假想核另作该要求。

## 3. 整数证书说明

<code>python3 -BI check_l19c.py</code>，依赖 SymPy、NumPy，不得关闭断言。

* 同 L19b §3 的 <code>template</code>，先对通用单极的移位 $0,1$ 清分母；$\mathcal P$ 对移位仿射，故以 $10\mathcal P_a=5(\mathcal P_0+\mathcal P_1)+3t(\mathcal P_1-\mathcal P_0)$ 恢复。<code>Tg</code> 使用 $Z$ 的正分母 $(z+b_1)(z+b_2)$。<code>cells</code> 将 (5) 的两栏分别减掉或加上对应目标；下行再乘正数 $y$。
* 主核固定 $j=L$。次核分两图：一图 $y=tS,\ z=tZ'$，$S\in[1,16/7]$；另一图保留 $y\in[2/5,1]$ 及原 $z$。因 $(16/7)(7/40)=2/5$，覆盖全部 $t\le y\le1$，两图对谱轴都没有截断。
* 每项按 $U$ 的各次系数片证明，$q$ 五片、$\mathcal P$ 六片；各片只约去公共非负单项式，主核 $q$ 的零次片无 $M$ 消因且所有投影系数严格正。其余参数先像 L19b 用正射影变换覆盖闭盒，最后保留每个 $(t,A,B,M)$ 的系数行，在该行上按交替轴 $z$ 及 $S$ 或 $y$ 最多各四次二分（主核第二轴为空变量）。<code>bisect</code> 返回所有尚未认证的行，必须为空；全程使用任意精度整数。
