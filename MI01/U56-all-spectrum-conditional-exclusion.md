# U56：四次对偶全谱的条件排除

**定理。** 在 $p=8/3$、固定任意有限两行输出空间、任意列数和相容矩形复块的 [G04](G04-global-extremal-pencils.md) 全局上界问题中，**不存在**满足
$$
                   \mathcal W(A)\ge\mathcal W(H),\qquad
 \mathcal W(R)=\|P R^2(I-P)\|_2^2                                      \tag{1}
$$
的严格极大值实现（即全局最大范数比 $\gamma>1$ 的实现；$P$ 为第一行投影，右边是 Hilbert–Schmidt 范数平方）。因此若有严格违例，全局极值必有 $\mathcal W(A)<\mathcal W(H)$。这里不对谱比、角度、列失配或重数再作限制；**尚未证明 (1) 必成立，故未解此指数全题**。经典证明，附精确多项式证书，非 Lean。

沿用 [U54](U54-quartic-no-mismatch.md) 记号，$s=4/3,\ q=4$，
$$
 V=C_p(T),\quad Q=TT^*,\quad S=VV^T=\begin{pmatrix}u&w\\w&v\end{pmatrix},
 \quad \|S\|_s=1,\quad \gamma=\|Q\|_s,
 \quad H=S^{1/3}=\begin{pmatrix}h&g\\g&l\end{pmatrix},
 \quad A=(Q/\gamma)^{1/3},\quad Z=A/\gamma.
$$
反设有 (1) 中的严格全局极值，则 $S\succ0,\ w,g>0$。置
$\eta=h/l>0,\ \rho=g^2/(hl)\in(0,1)$。下文不依赖 U52–U53 的谱窗结论，也不使用 U54 (1) 的谱窗假设；只复用四次恒等式和匹配三角测试。

## 1. 保留尺度的严格四次下界

记 $\mathcal C(R)=\operatorname{tr}P R(I-P)R^3$，
$\Delta=\mathcal C(A)-\mathcal C(H)>0$。按 [U05](U05-cross-gap.md) §§1–2 和 [U07](U07-two-column-curvature.md) §3，每个混合列 $(a_j,b_j)^T$ 的归一支撑矩阵（用 $Z=A/\gamma$ 而非 $A$）满足
$$
 J_j=H-e_j\begin{pmatrix}r_j&-1\\-1&1/r_j\end{pmatrix}\succeq0,
 \qquad r_j=b_j/a_j,\qquad
 \Delta=\sum_{a_j b_j>0}a_jb_j e_j .
$$
由行列式非负，
$e_j\le(hl-g^2)/(h/r_j+lr_j+2g)\le(\sqrt{hl}-g)/2$。
于是用 $w=g(h^2+hl+l^2+g^2)$ 得
$$
 \frac{4\Delta}{h^2l^2}\le 2\sqrt\rho(1-\sqrt\rho)(\eta+1+\eta^{-1}+\rho)
 \le \frac{\eta+\eta^{-1}+2}2
 <3\eta^2+\frac{3}{4\eta^2}.
 \tag{2}
$$
最后一步可将右端一半用 AM–GM 估为至少 $3/2$，另一半减 $(\eta+\eta^{-1})/2$ 后配方得至少 $-1/24-1/6$。

记 $D_1=h^4-\operatorname{tr}Z_{11}^4,\ D_2=l^4-\operatorname{tr}Z_{22}^4$。全局支撑的轴测试给 $D_i\ge0$。第二行伸缩的一阶式和 Hölder 给
$$
 lv-\Delta=\operatorname{tr}Z_{22}Q_{22}
             \le v(l^4-D_2)^{1/4},\qquad
 4\Delta\ge(v/l^3) D_2=[1+\rho\eta(\eta+2)]D_2.                       \tag{3}
$$
置 $D_x=\operatorname{diag}(\sqrt{x},1)$，$\Gamma_R(x)=\operatorname{tr}(D_x R D_x)^4$，
$F=\Gamma_H-\Gamma_Z,\ G=\Gamma_H-\Gamma_A$。由 [U04](U04-three-column-curvature.md) 与 [U51](U51-wigner-yanase-support.md) 的四次恒等式，
$$
 G(1)=G'(1)=0,\qquad
 a=G''(1)/2=4\Delta+2[\mathcal W(A)-\mathcal W(H)]\ge4\Delta .
$$
令 $m=\gamma^{-4}$。U54 §1 的纯多项式展开为
$$
 F(x)=(x-1)^2[m a x+(x-1)(xD_1-D_2)]
           +(1-m)[\Gamma_H(x)-(x-1)^3(xh^4-l^4)] .
$$
当 $x>1$，末方括号至少 $(3h^4+\tfrac34 l^4)x(x-1)^2$（同 U54 §1）。由 (2) 其严格大于 $4\Delta x(x-1)^2$，且 $1-m>0$。再用 (3) 得
$$
 F(x)>(x-1)^2[4\Delta x-(x-1)D_2]
       \ge (x-1)^2[1+x\rho\eta(\eta+2)]D_2,\qquad x>1.               \tag{4}
$$
注意 (1) 取等时仍有严格号。

## 2. 任意高失配的匹配交点

G04 保持 $S$ 消列到独立标量外积。此时 $Q$ 也不变：由逐列接触，新表 $Q'$ 有 $\operatorname{tr}A Q'=\gamma$，且 $\|Q'\|_s\le\gamma$，Hölder 取等唯一性给 $Q'=Q$。故 (1) 和 $\Delta$ 不变。三射线时 U04 给 $a\le0$，不可能。一射线与 $S\succ0$ 矛盾。两列若有零格，由 [L08](L08-triangular-stability.md) §1 的普通上三角比较排除（见 [U49](U49-upper-near-three.md) §4）。故取 $V$ 二阶逐项正，交换列令 $\det V>0$。

U07 (1) 给 $a\le4(g_{\rm mis}/w)^2\Delta$，故 $|g_{\rm mis}|\ge w$。同时反转行列使 $g_{\rm mis}\ge w$，这不改变 (1)，并重记交换后的 $h,l,\eta,\rho$ 等。放
$$
 R=V_{11}/V_{21}>u/w,\quad z=gR/h,\quad
 M(x)=x^2\eta^2+(1+\rho)x\eta+1,\quad
 N(x)=x(x^2\eta^2+2\rho x\eta+\rho).
$$
U54 §2 的消分母式 $E(gR)$ 除以 $h^3l^4(1-\rho)>0$ 即
$$
 \mathcal L(z)=(\rho\eta^2+2\eta+1)z^2
  -2[\rho\eta^2+(\rho^2-\rho+2)\eta+\rho]z+\rho(\eta^2+2\eta+\rho)
 \ \ge\ 0 .                                                        \tag{5}
$$
这里 $R>u/w$ 是因 $u/w$ 为两列比值的严格加权平均，因此消去另一列比值只用 $Rv-w>0$ 和两比值严格有序。连续函数 $N(x)/M(x)$ 在 $x=1$ 等于 $gu/(hw)<z$，在正无穷趋于无穷。故有 $x>1$ 使 $N(x)/M(x)=z$，不需要假设交点大于二、也不要求唯一。

写 $H_x=D_x H D_x$，令 $H_x^3=LL^T$ 且 $L=\left(\begin{smallmatrix}\alpha&0\\\beta&\tau\end{smallmatrix}\right)$，三参数均正。直接算得
$$
 \frac{g\sqrt{x}\alpha}{h\beta}=\frac{N(x)}{M(x)}=z,\qquad
 \frac{\tau^2}{l^3}
   =\frac{\det(H_x)^3}{l^3(H_x^3)_{11}}
   =\frac{(1-\rho)^3 x^2\eta^2}{x^2\eta^2+2\rho x\eta+\rho}.
$$
故 $\sqrt{x}\alpha/\beta=R$，由 U49 §4 匹配三角测试得 $F(x)\le \tau^2 l^{-3}D_2$（该节测试在本固定指数适用）。若 $D_2=0$ 就已与 (4) 矛盾；否则
$$
 \mathcal P=(x-1)^2[1+x\rho\eta(\eta+2)](x^2\eta^2+2\rho x\eta+\rho)
               -(1-\rho)^3x^2\eta^2<0.                              \tag{6}
$$
特别 $(x-1)^2<(1-\rho)^3$，故 $0<x-1<1-\rho$。

## 3. 三角形上的代数证书

最后需要以下有限的多项式非负性：
$$
 \mathcal B=(\rho+x\eta^2)\mathcal P-M(x)^2\mathcal L(N(x)/M(x))
        \ \ge\ 0\qquad (\eta>0,\ \rho\ge0,\ y=x-1\ge0,\ \rho+y\le1).   \tag{7}
$$
这与 (5)–(6) 立即矛盾。为复核 (7)，代 $x=1+y$，仅有 $\eta^i$、$i=1,\dots,5$ 五级。对每级取其 $(\rho,y)$ 总次数 $n$，把每个单项式 $t_{jk}\rho^j y^k$ 乘以 $(\rho+y+b)^{n-j-k}$，其中 $b=1-\rho-y$。展开后 $\rho^a y^d b^{n-a-d}$ 的系数为
$$
 \sum_{j\le a,\ k\le d} t_{jk}
       \binom{n-j-k}{a-j}\binom{n-a-k}{d-k}.
$$
五级的 $(n,\text{系数个数},\min,\max)$ 分别为
$(6,28,0,54)$、$(7,36,0,533)$、$(7,36,0,1294)$、$(7,36,0,1076)$、$(7,36,0,610)$，全部非负。
[check_U56.py](check_U56.py) 用整数多项式和二项系数逐项重算，并检查 (5) 的消元；运行方式为 `python3 -I check_U56.py`，启用断言。
