# U54：$p=8/3$ 的谱窗不再要求限制两列失配

**定理。** 在任意固定有限两行输出维数上，允许任意列数和相容复矩形块。设 $\gamma>1$ 是 [G04](G04-global-extremal-pencils.md) 的严格全局上界极大值，$p=8/3,\ S=C_p(T)C_p(T)^T$。则它的任何实现均满足
$$
          \boxed{\quad \lambda_{\min}(S)/\lambda_{\max}(S)<4913/15625.\quad}
$$
这里**既无限制角度，也无限制两列失配**，但仍是对严格全局极值的结论，不能直接声称所有满足相反谱窗的输入都已证明比较。经典推导附有理恒等式复核，非 Lean。

沿用 [U52](U52-quartic-angular-window.md) 和 [U49](U49-upper-near-three.md) 的记号，取
$$
 q=4,\quad s=4/3,\quad V=C_p(T),\quad Q=TT^*,\quad
 S=VV^T=\begin{pmatrix}u&w\\w&v\end{pmatrix},\quad
 H=S^{1/3}=\begin{pmatrix}h&g\\g&l\end{pmatrix},\quad
 A=(Q/\gamma)^{1/3},\qquad Z=A/\gamma .
$$
令 $\operatorname{tr}S^s=1$。严格极值下 $S\succ0,\ w,g>0$。反设 $t=\lambda_{\min}(H)/\lambda_{\max}(H)\ge17/25$。则
$$
 \eta=h/l\in[2/3,3/2],\qquad
 \rho=g^2/(hl)\le ((1-t)/(1+t))^2\le (4/21)^2<1/25.
 \tag{1}
$$
第一式由 Rayleigh 界，第二式用 $hl\le(\operatorname{tr}H)^2/4$ 和 $\rho=1-\det H/(hl)$。

## 1. 不限制失配的四次伸缩下界

**只用 U52 的证明，尚不假定其两列条件。** U52 §1 使用 $\mathcal W(A)\le\mathcal W(H)$ 作输入，其他极值条件（行质量、原始伸缩曲率及两行压缩）对任意实现都成立。其切势矛盾在本谱窗故给出
$$
        \mathcal W(A)>\mathcal W(H).
$$
这一步也可由 U53 §§1–5 的同一逻辑得到。由 [U05](U05-cross-gap.md) 有 $\Delta=\mathcal C(A)-\mathcal C(H)>0$。且
$$
 \Delta=\operatorname{tr}Z_{12}Q_{21}-gw
       \le(\sqrt{hl}-g)w,\qquad 4\Delta<3h^2l^2 .                 \tag{2}
$$
确实，各归一混合列的交叉迹由 $Z\succeq0$ 和两轴上界 $\|Z_{11}\|_4\le h,\ \|Z_{22}\|_4\le l$ 及 Cauchy–Schwarz 至多 $\sqrt{hl}$。又 $w=g(h^2+hl+l^2+g^2)$，故由 (1) 及 $\eta+\eta^{-1}\le13/6$，
$4\Delta/(h^2l^2)\le4\sqrt\rho(\eta+1+\eta^{-1}+\rho)<3$。

定义 $D_1=h^4-\operatorname{tr}Z_{11}^4,\ D_2=l^4-\operatorname{tr}Z_{22}^4$，均非负。第二行质量相同给
$$
 \operatorname{tr}Z_{22}Q_{22}=lv-\Delta,\qquad
 D_2\le l^4-(l-\Delta/v)^4\le4l^3\Delta/v<4\Delta ,               \tag{3}
$$
因为 $\|Q_{22}\|_s\le v$，且 $v=l^3+(h+2l)g^2>l^3$。

记 $D_x=\operatorname{diag}(\sqrt x,1)$，在块空间按行作用，$R_x=D_xRD_x,\ \Gamma_R(x)=\operatorname{tr}R_x^4$。设
$$
 G(x)=\Gamma_H(x)-\Gamma_A(x),\qquad F(x)=\Gamma_H(x)-\Gamma_Z(x).
$$
由迹循环 $\Gamma_R$ 是次数至多四的多项式。$G(1)=G'(1)=0$，且 [U04](U04-three-column-curvature.md) (1) 及 [U51](U51-wigner-yanase-support.md) 给
$$
 a:=G''(1)/2=2(\mathcal D_4(A)-\mathcal D_4(H))
             =4\Delta+2(\mathcal W(A)-\mathcal W(H))>4\Delta .
$$
这里 U04 的变量为 $\log x$，因零一阶导数，二阶导数不变。令 $m=\gamma^{-4},\ \zeta=1-m>0$。用 $mG$ 的四次系数 $D_1-\zeta h^4$、常数 $D_2-\zeta l^4$ 和二次接触，得
$$
 F(x)=(x-1)^2\big[m ax+(x-1)(xD_1-D_2)\big]
         +\zeta\,[\Gamma_H(x)-(x-1)^3(xh^4-l^4)].
$$
当 $x>1$，方括号至少为
$$
 h^4(3x^3-3x^2+x)+l^4(1+(x-1)^3)
 \ \ge\ (3h^4+\tfrac34 l^4)x(x-1)^2
 \ \ge\ 3h^2l^2 x(x-1)^2 .
$$
第一步因 $H$ 各项非负可略去交叉项；第二步用 $1-y+y^2\ge3/4$，$y=1/(x-1)$。由 (2)–(3)，
$$
       \boxed{\quad F(x)>(x-1)^2[4\Delta x-(x-1)D_2]
                      >(x-1)^2D_2\qquad(x>1).\quad}                 \tag{4}
$$

## 2. 高失配迫匹配尺度大于二

按 G04 对任意实现作标量外积线性消列，保持 $S$ 及极大值，得到至多三条独立射线。三射线由 U52 排除。一列与 $S\succ0$ 不相容；两列中出现零格则为三角或更少槽，由 [L08](L08-triangular-stability.md) §1 的普通上界排除（见 U49 §4 的适用说明）。故余下两列 $V$ 逐项正，交换列使 $\det V>0$。U52 还排除 $|g_{\rm mis}|\le w$。如 U49 §1，同时反转行列可使 $g_{\rm mis}>w$，(1) 仍成立。下文对这个实现使用 §1。

定义
$$
 \mathcal R(x)=D_x H_x^3 D_x
     =\begin{pmatrix}u_x &g T_x\\g T_x&v_x\end{pmatrix},\qquad k=g^2,
$$
其中
$$
 u_x=h^3 x^4+2hkx^3+lkx^2,\quad
 v_x=l^3+2lkx+hkx^2,\quad
 T_x=h^2 x^3+(hl+k)x^2+l^2x .
$$
以下专记 $T_\circ=T_x|_{x=1}=w/g$，大写 $U,V_0,Y$ 分别指 $u_x,v_x,T_x$ 在 $x=1$ 的导数。由 [U07](U07-two-column-curvature.md) §2，
$$
 g_{\rm mis}=\det(V)(V^{-1}\mathcal R'(1)V^{-T})_{12}.
$$
写 $R=V_{11}/V_{21},\ R'=V_{12}/V_{22}$，则 $R>u/w>R'>0$，因为 $u/w$ 是两比的严格加权平均。又 $R'=(Rw-u)/(Rv-w)$。于是
$$
 g_{\rm mis}=\frac{-U+(R+R')gY-RR'V_0}{R-R'} .
$$
取 $z=gR$，以 $Rv-w>0$ 消分母，$g_{\rm mis}>w$ 等价于 $E(z)>0$，其中
$$
 E(z)=(vY-T_\circ V_0-T_\circ v)z^2+
    (u V_0-v U+2k T_\circ^2)z+k(T_\circ U-uY-uT_\circ).
$$
该二次式首项为 $hl^2(1-\rho)(h^2\rho+2hl+l^2)>0$。左端点 $z=u/T_\circ$ 对应 $R'=0$，此时 $g_{\rm mis}=gY-wU/u<0$，因为 $Y<3T_\circ,\ U>3u$（后者等价于 $h^3>lk$，见 (1)）。故 $E(u/T_\circ)<0$。

另一测试点为
$$
 d=4h^2+2hl+l^2+2k,\qquad
 z_2=u_2/T_2=(8h^3+(8h+2l)k)/d .
$$
直接展开并略去非负项有
$$
 \begin{aligned}
 \frac{-d^2 E(z_2)}{h^6 l^5(1-\rho)}
 \ \ge\ &32-(16\eta^3+80\eta^2+60\eta+108)\rho\\
 &-(104\eta+12+104/\eta+24/\eta^2+1/\eta^3)\rho^2-32\rho^3\\
 \ \ge\ &32-432/25-400/625-32/15625>0.
 \end{aligned}
$$
[check_U54.py](check_U54.py) 核验该多项式差与首项。因此开口向上的 $E$ 在两测试点之间皆负。因 $z>u/T_\circ$ 且 $E(z)>0$，必有 $z>z_2$。连续函数 $u_x/T_x$ 在 $x\to\infty$ 时趋于无穷，故存在 $x>2$ 使 $u_x/T_x=z$。

## 3. 三角测试矛盾

令 $H_x^3=LL^T$，其中 $L$ 为下三角，第一列 $(\alpha,\beta)^T$，第二列 $(0,\tau)^T$，三者均正。上式给
$\sqrt{x}\alpha/\beta=u_x/(gT_x)=R$。由 U49 §4 的匹配三角测试（该节 (4) 只需固定指数的匹配与接触，不用趋近 3），
$$
 F(x)\le \tau^2 l^{-3}D_2\le D_2.
$$
最后一步因 $\tau^{-2}=(H_x^{-3})_{22}\ge ((H_x)_{22})^{-3}=l^{-3}$，对谱分布用标量 Jensen 即可。这与 (4) 和 $x>2$ 矛盾。至此已排除本谱窗所有列数的严格全局极值。

证书复现：在本目录执行 `python3 -I check_U54.py`（Python 3，SymPy 1.14，启用断言）。
