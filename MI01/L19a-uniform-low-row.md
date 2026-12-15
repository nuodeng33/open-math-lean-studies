# L19a：连续低指任一行的统一 $5/8$ 移位

**定理。** 取 $3\le q\le4,\ p=2q/(q+1)$。在 [L18b §2](L18b-lower-open-window.md) 的低指配对接口中，任意 $0<t<1,\ r=t^2$、任一行在第一谱点的权 $0<\omega<1$，均可选择可用势的变分 $f$ 及固定移位 $a=5/8$，使
$$
      p_r>r p_1,\qquad q_f>0,\qquad \Pi_{f,a}(x)\ge0\quad(x\ge0).    \tag{1}
$$
这里 $p_h=f'(h)$，$q_f,\Pi$ 完全按 [L18 (7)](L18-paired-lower.md)。特别地，对 $3<q\le4$，结合 [L19 (4)](L19-two-channel-support.md) 排除
$uv=t^2+w(1-w)(1-t^2)^2\ge25/64$
的严格全局下界最坏点（须有三条独立的标量列外积）。因两行可各取 $5/8$，L18 §3 迫 $\mathcal W(W)\ge\mathcal W(H)$，而 L19 给严格反向。$uv$ 更小时仍需另一行适当降移位或另证，且这里不排除两列。实、复有限矩形块通用；经典推导附[精确整数证书](check_l19a.py)，未 Lean。

## 1. 可用的两种变分及两极分离

记
$$
 d=2/q,\quad m=2+d,\quad\kappa=2m,\quad k=2-d,\quad z=\sqrt x .
$$
于是 $1/2\le d\le2/3,\ 5\le\kappa\le16/3,\ 4/3\le k\le3/2$。取 $L=53/50$，按 L18b (2) 解 $y\in(t,1)$，即
$$
 \omega=\frac{t^\kappa(L^\kappa-1)(1-y^\kappa)}
 {(1-t^\kappa)(L^\kappa y^\kappa-t^\kappa)} .
$$
右端从 $1$ 严格减至 $0$。低指有限行伸缩得可用变分
$$
 F=(L^\kappa-1)(L^\kappa-t^\kappa)g_L
       +(1-y^\kappa)(y^\kappa-t^\kappa)g_y,\qquad
 g_j(x)=\frac{x^m(j^{-2d}-x^{-d})}{x^m-j^{2m}} .                  \tag{2}
$$
零处连续取零，重合用极限。另一个可用变分是 $x^k$：由 [L17a (1)](L17a-dual-moment-large-spectrum.md) 在本行投影上的压缩，对 $Y=W^{q/2}$ 的行谱分布取
$V(\nu)=(\int x^k d\nu)^{q/(q-1)}$。这是二次齐次凸势，经对角 Jensen 有 L18 (3)；标量参考处分布的 $k$ 阶矩非零，故可除去变分的正常数。L17a (1) 的行压缩直接来自带符号 Euler，在 $q=3$ 也相同，无须 L19 的端点延拓。

这两变分各有 $p_r>r p_1$。对 $x^k$ 直接；对 $g_j$ 令 $R=(x/j^2)^m$，$g_j'(x)/x$ 为正常数乘
$$
          \frac{2+dR-mR^{d/m}}{(R-1)^2}.
$$
分子是 $-mR^{d/m}$ 在 $1$ 的一阶 Taylor 余量，二阶导数严格正且严格递减；由积分余项，上式同样严格递减。

### 1.1 去两极的 Stieltjes 因子

定义
$$
 C=2\cos(\pi/m),\ D=2-C^2,\ A=D-C,\ B=2-CD,\qquad
 \Phi(2\cosh u)=\frac{\sinh(du)}{\sinh(mu)},\quad
 \mathcal B(s)=(s-C)(s+D)\Phi(s).
$$
有
$$
             \mathcal B(s)=1+\int_{[2,\infty)}\frac{d\nu(\chi)}{s+\chi},
             \qquad d\nu\ge0,\quad s\ge2 .                         \tag{3}
$$
确实，取主支 $u=\operatorname{arcosh}(s/2)$，比值是偶函数，$u=0$ 可去。$|\Im u|<\pi$ 内非零分母零点只来自 $\pm i\pi/m,\pm 2i\pi/m$，对应 $C,-D$，均已消去。故只剩 $(-\infty,-2]$ 割线。上侧 $s=-2\cosh v+i0,\ u=v+i\pi,\ v>0$，
$$
 \Im\Phi(s)=\frac{\sin(m\pi)\cos(m\pi)\sinh(2v)}
                 {|\sinh(m(v+i\pi))|^2}\le0 .
$$
乘子 $(s-C)(s+D)>0$。端点 $-2$ 有界，复无穷端 $\mathcal B-1=O(|s|^{-1})$，因 $e^u\sim s,\ 2d\ge1$。故由割线 Cauchy 积分得 (3)，密度为 $-\pi^{-1}\Im \mathcal B(-\chi+i0)$。$m=5/2$ 恰 $\mathcal B=1$，不要求正总质量。

用 $M=1-1/\mathcal B(2)$，其中 $\mathcal B(2)=(2-C)(4-C^2)d/m$。置 $U=\chi-2\ge0$，定义
$$
 G_j(z^2)=
 \frac{z^4}{z^4+Ajz^3+Bj^2z^2+Aj^3z+j^4}
 \left(1-M\frac{(z-j)^2}{z^2+(U+2)jz+j^2}\right).                  \tag{4}
$$
则 $g_j=j^{-2d}\mathcal B(2)\,\mathbb E G_j$。这是把 $s=z/j+j/z$ 代入 (3)，以 $\nu(d\chi)/[(2+\chi)(\mathcal B(2)-1)]$ 为概率权得到；$M=0$ 时任取 $U=0$ 即可。正紧 $x$ 上 (4) 及一阶导对 $U$ 一致有界，故可逐项取线性量 $q_f,\Pi$。零处直接取值。**没有把单个有理核当成可用势。**

除去 (2) 的正常数 $(L^\kappa-1)(L^\kappa-t^\kappa)L^{-2d}\mathcal B(2)$，真实变分为 $\mathbb E(G_L+\rho G_y)$，且
$$
 0\le\rho=\left(\frac yL\right)^4
 \frac{(1-y^\kappa)(1-(t/y)^\kappa)}
      {(L^\kappa-1)(1-(t/L)^\kappa)}
 \le \bar\rho=\frac52 y^4\left(1-(t/y)^5\right).
$$
用 $y>t/L,\ 1-b^\kappa\le(\kappa/5)(1-b^5)$ 对 $b=t/y$，以及 $(16/15)/(L^4(L^5-1))<5/2$。

## 2. 以有理函数下控真实纯幂的余量

令 $h=1-A,\ c=(5h+4h^2)/3,\ \beta=3/20+7h/50$。置 $Z(z^2)=z^3(1+c/(1+z))$。我们有
$$
        q_Z,q_{x^k}>0,\qquad
        \frac{\Pi_{x^k,a}}{q_{x^k}}\ \ge\
        \frac{\Pi_{Z,a}}{q_Z}.                                    \tag{5}
$$
这里下标 $x^k$ 表示函数。先说明 $0\le h\le(12/5)(d-1/2)$。在 $d=1/2$ 有 $C_0=(\sqrt5-1)/2<0.619,\ h=0$；在上端 $C=\sqrt{2-\sqrt2}<0.7654$。因 $C$ 递增且 $C'(d)\le176/175$（用 $\pi<22/7$），故 $h=(C-C_0)(1+C+C_0)$ 满足所述界。令 $\delta=d-1/2$，则
$$
     c\le4\delta+8\delta^2\le4\delta/(1-\delta)^2.
$$

对 $0<r<1$ 的 Hermite 差商，$q_f=-[r,r,1,1]f$，且
$$
  \frac{\Pi_{f,a}(x)}{(x-1)^2(x-r)^2}
      =[x,r,r,1,1]f-\frac{q_f}{x+a}.
$$
这是 L18 (7) 减去三次 Hermite 插值多项式；在 $1,r$ 取极限。纯幂为正常数乘 $\int_0^\infty u^{k-2} x^2/(x+u)\,du$；$Z$ 则为 $1/\pi$ 乘相同积分但改权成 $u^{-1/2}(1+c/(1+u))$，由部分分式直接核验。对核 $x^2/(x+u)$，$q_f=u^2/[(u+r)^2(u+1)^2]$，四阶差商是其乘 $1/(x+u)$。故 (5) 等价于在相应归一概率密度下比较 $1/(x+u)$ 的期望，两密度之比为正常数乘
$$
          u^{-\delta}/(1+c/(1+u)).
$$
它单调不增，因为关于 $\log u$ 的对数导数不大于
$-\delta+(\sqrt{1+c}-1)/(\sqrt{1+c}+1)\le0$。用两同向单调函数的协方差非负即得 (5)，零端由连续性。各积分在正节点的一阶导及所用差商均绝对收敛。因而只须给 $\mathbb E(G_L+\rho G_y)+\beta Z$ 证 $q_f>0,\Pi\ge0$；**实际使用**的可用变分为
$$
            f=\mathbb E(G_L+\rho G_y)
              +\beta(q_Z/q_{x^k})x^k ,
$$
它的 $p_r>rp_1$ 由 §1 验证。

## 3. 相互独立的两个整数证书

写 $\mathcal P(f)=(z^2+a)\Pi_{f,a}(z^2)/[(z-1)^2(z-t)^2]$，用双零连续延拓。以 $a=5/8$，固定
$$
       Q_*=\tfrac{11}{100}(1-t),\qquad
       P_*=\tfrac3{50}(1-t) z(1+z/2).
$$
对每个 $0<t<y<1$、$z,U\ge0$，在下述量独立变化的闭盒中，
$$
     0.648\le A\le1,\qquad 0.917\le B\le1,\qquad 0\le M\le1/16,       \tag{6}
$$
整数证书核对
$$
 \begin{array}{ll}
 q_{G_L+\beta Z}>Q_*, & \mathcal P(G_L+\beta Z)\ge P_*,\\
 \bar\rho q_{G_y}\ge-Q_*, & \bar\rho\mathcal P(G_y)\ge-P_*.
 \end{array}                                                       \tag{7}
$$
(6) 适用：$C$ 上端前已给出；$2-C^2-C$ 与 $2-2C+C^3$ 在本段均递减，下端取值一。$M\ge0$ 由 (3)；$M$ 上界用 $d\in[i/600,(i+1)/600],\ i=300,\ldots,399$ 的有理端点，在左端以 $\pi<22/7$ 和余弦交错展开到六次下界 $C$，在右端上界 $d/m$。脚本逐区间得 $\mathcal B(2)\le16/15$。由 (7) 和 $0\le\rho\le\bar\rho$，对每个有理核都满足所需两式，取平均并用 (5)，证毕。

### 整数重放说明

运行 <code>python3 -BI check_l19a.py</code>（SymPy、NumPy；禁止关闭断言）。脚本不使用浮点接受判定。具体：

1. 对 $f(z^2)=n(z)/D(z)$，<code>temp</code> 把 $q_f,\mathcal P(f)$ 分别乘
   $T=2(1+t)^3D(t)^2D(1)^2$ 与 $TD(z)$，由多项式整除构造分子。函数 (4) 用 $y$ 表示任一极点；主项代 $y=L$。$Z$ 用 $D(z)=z+1$。一阶导均对 $x=z^2$ 取，<code>diff</code> 已含 $1/(2z)$。
2. (7) 每个不等式清正分母后，逐个 $U^i$ 检查非负，$q$ 次数至多四，$\mathcal P$ 至多五；主项 $q$ 的常数片全严格正。<code>assemble</code> 的六轴依次是 $(t,1,A,B,M,z)$ 或 $(X,y,A,B,M,z)$，后者 $t=Xy$。只约掉公共非负单项式；主项 $q$ 的 $U^0$ 片不约去 $M$，故其严格性不受影响。
3. 前五轴仿射盒 $[l,h]$ 用 $s=(l+hT)/(1+T)$ 乘 $(1+T)^n$ 及必要正整数清分母，$n$ 为该轴次数；$z$ 直接取非负轴。若需细分，同次系数向量按 $T\mapsto T/(2+T)$ 或 $T\mapsto1+2T$ 拆成两半，前者乘 $(2+T)^n$。<code>certify</code> 对不再细分的轴只保留有负系数的指标段，因其余系数向量经正变换仍非负。分支覆盖整条半轴，端点由连续性。

重放的叶数向量依次为主 $q$：`1 1 1 1 1`，主 $\mathcal P$：`6 5 5 4 4 4`，次 $q$：`2 2 2 2 2`，次 $\mathcal P$：`16 17 17 17 17 19`。
