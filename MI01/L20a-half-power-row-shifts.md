# L20a：低指的两极整数证书与平衡权三分幂排除

**范围。** 设 $q\ge4,\ p=2q/(q+1)$。固定两个有限输出维数，允许全部有限相容列与列宽，取一个严格下界全局最坏点，记
$$
 C=C_p(T),\quad S=CC^\top,\quad Q=TT^*,\quad
 s=q/(q+1),\quad \|S\|_s=1,\quad\gamma=\|Q\|_s<1,\quad
 W=(Q/\gamma)^{1/(q+1)},\quad H=S^{1/(q+1)}
$$
如 [L05](L05-three-ray-lower-bound.md)。一般严格最坏点有 $H\succ0,\ H_{12}>0$。记
$$
 \rho=\lambda_{\min}(H)/\lambda_{\max}(H),\quad t=\rho^{q/4},\quad
 r=t^2,\quad0<t<1,\quad 0<w\le1/2 ,
$$
其中 $w$ 是两行中较小的标量最大谱点权；横跨两行和标量端对应地取投影 $P$。记
$\mathcal W_b(X)=\operatorname{tr}P X^b(I-P)X^{q-b}$。

* 每一行独立有 [L18 (7)](L18-paired-lower.md) 的正差商证书。移位可取 $13/20$；在 $t\ge2/5$ 可降为 $49/100$；在 $t\ge9/20$ 可降为 $9/20$。
* 若 $t\ge9/20$（任意权），或 $t\ge2/5$ 且
  $r+w(1-w)(1-r)^2\ge(49/100)^2$，则 $\mathcal W_{q/2}(W)\ge\mathcal W_{q/2}(H)$。
* 特别在
$$
             4<q\le6,\qquad t\ge2/5,\qquad
                w\ge\frac{t^2}{1+t^2}                               \tag{1}
$$
不存在有三条独立标量列外积的严格下界全局最坏点。此项使用**三分幂**比较。$q=4$ 已由 [L19-final](L19-final-lower-three-halves-to-eight-fifths.md) 在全部谱、权下单独处理。

这是经典证明附[精确整数证书](check_l20a.py)，**不排除**其余参数、一般两列或非最坏点，不是完整的新指数区间。各结论均无输出维数、实复标量域、原块秩及梯度符号限制。

## 1. 从真实行伸缩到一个公共有理核

令两端 $W,H$ 同除以原 $\lambda_{\max}(H)$，沿用字母；以上各比较与秩、权不变。令 $Y=W^{q/2},Y_0=H^{q/2}$，后者谱为 $1,r$。对 $D_x=\sqrt x P+I-P$，有
$$
 \operatorname{tr}(D_x W^{q+1}D_x)^s\ge\operatorname{tr}(D_x H^{q+1}D_x)^s,\qquad
 \operatorname{tr}W^q=\operatorname{tr}H^q,\qquad
 \operatorname{tr}P W^q=\operatorname{tr}P H^q .
$$
由全局性和 $x=1$ 处导数直接得；奇异时在 $W^{(q+1)/2}D_x^2W^{(q+1)/2}$ 的固定支撑求导。对任一行，取
$$
 d=2/q\in(0,1/2],\quad m=2+d,\quad\kappa=2m>4,\quad z=\sqrt x .
$$
注意 $m s=2$。给定 $L>1$，按 [L20 §3](L20-integer-degree-positive-mixing.md)（$k=2$）取 $t<y<1$ 使
$$
 \omega=\frac{t^\kappa(L^\kappa-1)(1-y^\kappa)}
 {(1-t^\kappa)(L^\kappa y^\kappa-t^\kappa)}\in\{w,1-w\}.
$$
右边从 1 严格减到 0。于是存在二次齐次的行势，在参考谱分布变分 $f$ 满足 $f'(r)>r f'(1)$；对 $PYP$ 的谱基对应分布，其势之和不超过参考值。由 L20 (3)，去掉同一正常数后
$$
 \begin{aligned}
 f&=\int(G_L+\eta_\kappa G_y)\,d\mu(\chi),\\
 G_j(z^2)&=\frac{z^4}{D_j(z)},\qquad
 D_j(z)=(z^2-C_*jz+j^2)(z^2+\chi jz+j^2),\\
 \eta_\kappa&=\left(\frac yL\right)^4
       \frac{(1-y^\kappa)(1-(t/y)^\kappa)}{(L^\kappa-1)(1-(t/L)^\kappa)} .
 \end{aligned}                                                       \tag{2}
$$
这里两极共用同一概率测度；$C_*=2\cos(\pi/m)\in(0,(\sqrt5-1)/2]\subset(0,619/1000)$，$\chi\ge 2-C_*^2>809/500$。变分与积分可交换，一阶合流逐 L20 §2；不假设单项对应真实势。

实际有 $0<\eta_\kappa<\eta_4$。确实，取 $F(v)=v/(\exp(\kappa v)-1)$，$F(0)=1/\kappa$。在 $v\ge0$，$F$ 凸减，导数在 $[-1/2,0)$，正半轴上严格大于 $-1/2$（二阶导非负等价于 $(a-2)e^a+a+2\ge0$，$a=\kappa v$）。设 $a=-\log y,b=-\log(t/y),c=\log L$。则
$$
 \partial_\kappa\log\eta_\kappa
 = F(a)+F(b)-c-F(c)-F(a+b+c)
 \le F(0)-F(c)+F(a+b)-F(a+b+c)-c<0.
$$

## 2. 三张有理图

按 [L18 (7)](L18-paired-lower.md) 定义 $q_f,\Pi_{f,A}$，置
$$
          \mathcal P_A(f)=
 \frac{(z^2+A)\Pi_{f,A}(z^2)}{(z-1)^2(z-t)^2}
$$
在两点以连续延拓定义。各图的 $t$ 区间及 $(L,A)$ 为：

图 | $t$ | $L$ | $A$
---|---|---|---
1 | $(0,1)$ | $27/25$ | $13/20$
2 | $[2/5,1)$ | $26/25$ | $49/100$
3 | $[9/20,1)$ | $41/40$ | $9/20$

对于 $C_*\in(0,619/1000)$，$\chi\ge809/500$，$t<y<1$ 及 $z\ge0$，[整数证书](check_l20a.py) 验
$$
 q_{G_L}>0,\quad \mathcal P_A(G_L)>0,\qquad
 q_{G_L+\eta_4 G_y}\ge0,\quad \mathcal P_A(G_L+\eta_4G_y)\ge0.          \tag{3}
$$
由线性和 $\eta_\kappa$ 的严格上界，实际 $f$ 的 $q_f>0$，$\Pi_{f,A}\ge0$。在两行取同一图，置 $u=w+(1-w)r,\ v=1+r-u$，若 $A^2\le uv$，按 L18 §3 的代数配对即得 $\mathcal W_{q/2}(W)\ge\mathcal W_{q/2}(H)$。因 $uv=r+w(1-w)(1-r)^2\ge t^2$，图 3 无需权限制。这些结论不使用上界伸缩或未证的共轭转移。

## 3. 矩阵变量和三分幂的消元

在 (1) 中有 $w\ge r/(1+r)$，故
$$
 uv\ge\frac{2r(1+r^2)}{(1+r)^2}
 \ge\left.\frac{2r(1+r^2)}{(1+r)^2}\right|_{r=4/25}>(49/100)^2 .
$$
中间一步由求导（分子中含 $1-r+3r^2+r^3>0$）。故图 2 给半幂比较。将 [U64 §§1–3](U64-cubic-row-transfer.md) **纯代数**引理中的 $A$ 换成这里的 $W$、标量端 $H$ 不变、谱比仍为 $\rho$，总质量和两行质量已在 §1 配平。为区分两套 $t,u,v$，写
$$
 Z=W^{q/3},\quad Z_0=H^{q/3},\quad \tau=\rho^{q/3},\quad
 h=\sqrt\tau,\quad U=w+(1-w)\tau,\quad V=1+\tau-U.
$$
下面直接列出消元，不调用 U64 §4 的任何上界极值假设。

在两行 $Z$ 的压缩谱基下写对角块为 $\operatorname{diag}U_i,\operatorname{diag}V_j$，交叉块 $B$。记
$R=\sum U_i|B_{ij}|^2,\ S'=\sum V_j|B_{ij}|^2,\ D=R+S'=\mathcal W_{q/3}(W)$。
$\Delta$ 表示减去 $Z_0$ 的对应量。置 $b_U=(1+\tau-h-\tau/U)/(3U)$，$b_V$ 同理。则
$$
 \Delta D-b_U(2\Delta R+\Delta S')\ge0,\qquad
 \Delta D-b_V(\Delta R+2\Delta S')\ge0 .                              \tag{4}
$$
确如 U64 (2)–(5)：各行对 $Z$ 谱分布取 $m_{3/2}^2$，对角 Jensen 和半幂比较给两行势不超过各自标量参考。第一行记 $M=\operatorname{tr}P Z^3$，有
$\sum m_1m_2=M-D$，$\sum m_1^3=M-2R-S'$，第二行交换 $R,S'$。对势变分用
$$
 2(1+h)^3 z^3-
 [-h^3+3h(1+h+h^2)z^2+3(1+h+h^2)z^4-z^6]
 =(z-h)^2(z-1)^2[z^2+2(1+h)z+h]
$$
在 $x=z^2$ 的双切下界，固定一次矩再用三次齐次恢复，正得 (4)；零一次矩仅有零分布。

因为 $w\ge t^2/(1+t^2)=h^3/(1+h^3)$，有 $b_U\ge0,\ b_V>0$。以 $b_V,b_U$ 分别乘 (4) 相加，得
$$
 (b_U+b_V-3b_Ub_V)\Delta D\ge0,\qquad
 3U^2 V^2(b_U+b_V-3b_Ub_V)=h(U-\tau)(1-U)(1+h+h^2)>0 .
$$
故 $\mathcal W_{q/3}(W)\ge\mathcal W_{q/3}(H)$，权阈值等号时亦成立。三条独立外积时由 L05 (7)–(8) 及 [L19 (4)](L19-two-channel-support.md) 取 $a=q/3$（含 $q=6$），严格反向，矛盾。这里把半幂作为中间量，**没有**断言 $q>4$ 时半幂本身有 L19 的反向。

## 4. 整数验收方法

运行 <code>python3 -BI check_l20a.py</code>，需 SymPy、NumPy、断言开启。只以任意精度整数和有理数判定；计时不参与判定。引擎由 [U63](check_U63.py) 的整数通分框架改写，参数区间与不等式不同。

1. 对单极点，<code>temp</code> 分别用 $T=2(1+t)^3 D_j(t)^2 D_j(1)^2$、$T D_j(z)$ 清 $q$ 和 $\mathcal P$ 的分母，双节点以多项式整除核实。移位保留仿射两项；代入 $\chi=809/500+B$，逐个 $B$ 次数（$0\le i\le9$）核验。<code>mixed</code> 乘另一极的相应正分母及 $\eta_4$ 的分母，编码指数相加前逐维断言无进位。
2. 图 1 置 $t=Xy$，$0<X,y<1$。仅对混合 $\mathcal P$ 的 $z$ 轴分三域：$z=yZ,\ 0\le Z\le1$；$y=zY,\ 0<Y\le1,\ 0<z\le1$；$z=1+Z,\ Z\ge0$。图 2、3 用 $y=1-(1-t)Y,\ 0<Y<1$，保留 $z\ge0$。只约去内域严格正的公共单项式。对 $[l,h]$ 取正射影 $x=(l+hX)/(1+X)$ 并清正分母（高次从零起的前缀加法等价于二项式展开）。端点连续恢复。
3. 对最后一轴乘 $(1+Z)^3$；若系数仍有负，按轴顺序 $(3,1,0)$ 对非负自变量取 $X\mapsto X/(2+X)$、$1+2X$ 两个子图，前者清 $(2+X)^N$。在已不再细分的轴只保留含负系数的指标范围。要求所有叶系数非负。纯主极的 $B^0$ 片在 $z^0$ 上另查至少一个非零正系数；图 2、3 对 $t$ 下端另核。在实际内点均严格正，包括 $z=0$。这足以给出 (3) 的两个严格号。
4. 本次重放的射影系数共 4,583,578。图 1 混合 $\mathcal P$ 第二分域 $B^0$ 片 6 叶，图 3 混合 $q$ 各片 4 叶，其余各片各 1 叶。此证书不验极值论证本身，未作 Lean 核验。
