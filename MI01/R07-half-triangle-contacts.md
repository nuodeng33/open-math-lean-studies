# R07：退化双正接触的半三角 Euler 估计与远斜率门槛

**范围。** 固定 $3<t<\infty,\ p=2t/(t+1)$，写
$K=t-1,\ \alpha=1/t,\ q=2t/K,\ s=q/2$。
在 [L05](L05-three-ray-lower-bound.md) 的未正则严格下界全局最坏点中，
记 $H$ 的小大特征值比为 $b$，首谱单位向量为 $(u,v)$，换行使 $u\ge v>0$。
设
$$
     \sigma=b^{K/2},\qquad \tau=b^{t/2},\qquad b\to0,\qquad
                 \tau/v\to0,\qquad v\le C_0\sigma .               \tag{1}
$$
以下常数允许依赖固定 $t,C_0$ 及所指接触的斜率界；允许维数变化、总 Gram 奇异、
零原块和任意轻的列。梯度指**真梯度** $V=J_p(C_p(T_0))$，斜率是第二分量除第一分量。
双正即两项均严格正。

1. **两接触命题。** 若有两条不同双正斜率 $0<z<r$，且 $z\le C_1v$，
则 $br/v$ 的下极限严格正。等价地，不存在 (1) 及 $z=O(v),\ r=o(v/b)$ 的序列。
这项是对两条实际接触的比较，不需要外部符号定理，也不假设有第三列。
2. **三列推论。** 若 (1) 的最坏点恰有三条非零列，外积独立，且至少两条双正，
则必有一条上负下正，另两条斜率满足
$$
            z\sim v,\qquad r\gtrsim v/b,\qquad
            \frac{V_{2,r}^2}{\sigma^2\lambda_{\max}(H)^K}\to0 .     \tag{2}
$$
下标 $r$ 表斜率较大那列。末式需另证，不能由交叉质量直接读出。
若另用 [D01](D01-davis-source-audit.md) 所列 Davis Opposite 外部定理，
则“至少两条双正”由严格违例自动满足。不把这些极值限制转用于任意给定输入。
不排除 $r$ 真的很大，也不处理 $v=O(\tau)$；对 $t\to\infty$ 不宣称一致。
经典论证，未 Lean。

## 1. 斜率归一与接触导数

沿用 L05 的 $H,W,\gamma$，记
$$
 h=H_{11},\quad H_0=H/h=\begin{pmatrix}1&k\\ k&l\end{pmatrix},
 \quad W_0=\gamma W/h=\begin{pmatrix}S&C\\ C^*&Q\end{pmatrix},\qquad R=H_0^K .
$$
于是 $k\sim v,\ l\sim b,\ R_{11}\to1,\ R_{12}\sim k,\ R_{22}\asymp\sigma^2$，
$\operatorname{tr}W_0^t=\gamma^t\operatorname{tr}H_0^t$。
这里 $C$ 是交叉块，$\gamma<1$ 是最坏点的平方范数比。
对任一双正列，记斜率为 $x$，上下对偶形状为 $A_x,B_x$，均有单位 Schatten $q$ 范数。
置 $E_x=(A_xA_x^*)^{1/K},\ F_x=(B_xB_x^*)^{1/K}$，故
$\operatorname{tr}E_x^t=\operatorname{tr}F_x^t=1$。
由 L05 (3)–(6) 及其取等处的微分，有 $0<d_x\le l$，使
$$
 \begin{gathered}
 \operatorname{tr}S E_x^K=1-x^2d_x,\qquad \operatorname{tr}Q F_x^K=l-d_x,
 \qquad \langle A_x,C B_x\rangle=k+xd_x,\\
 SA_x+x CB_x=(1+kx)E_x A_x,\qquad
 W_0\preceq (1+kx)E_x\oplus(l+k/x)F_x .                         \tag{3}
 \end{gathered}
$$
配对取实部。正性来自 L05 (6) 的严格性；半正定序由在列 $(A_x;xB_x)$
处添加一维输入取右导，见 [L12a](L12a-near-rank-one-contacts.md) (10)，
其推导只需该列双正、$s>1$。补零后可把所有测试先压回实际输出空间；
右端标量范数二次式系数非负，故原单列盖仍成立。没有沿原零槽微分。
用 $x=r$ 的盖测 $(A_z;rB_z)$，令
$$
 f_1=1-\operatorname{tr}E_r E_z^K,\qquad f_2=1-\operatorname{tr}F_r F_z^K .
$$
皆非负，且
$$
             (1+kr)f_1+r(k+lr) f_2\le d_z(r-z)^2.                \tag{4}
$$

以下反设 $z=O(k),\ br/k\to0$。于是 $r=o(k/b)=o(1)$，
用到了 $k\lesssim b^{K/2}$ 且 $K>2$。全程 $d_z,d_r$ 可任意趋零，
误差相对于真亏量，不使用违例幅度下界。

## 2. 小斜率给出共同模板

同步在两行各作一次左酉，使 $A_z=E^{K/2},\ B_z=F^{K/2}$，
$E=E_z,\ F=F_z$。补成等大方块后这是左极分解的酉延拓。
真实列内相位未改变，(3) 及配对同时成立。写 $d=d_z$，$L=\sigma^2/k^2$，
则 $L\gtrsim1,\ bL\to0$。有
$$
 \|E^{t/2}-F^{t/2}\|_2^2\lesssim Ld,\qquad
 \|W_0^{t/2}-H_0^{t/2}\otimes E^{t/2}\|_2^2\lesssim\sigma^2 d.        \tag{5}
$$
为核对常数，取 $D=E^K\oplus F^K$，$X_0=D^{1/2}(R\otimes I)D^{1/2}$。
以 $m_0=\operatorname{tr}H_0^t\asymp1$ 记共同标量尺度，则
$$
 \operatorname{tr}W_0 X_0=m_0-d\,(z,-1)R(z,-1)^\top
                       \ge m_0-O(\sigma^2d).
$$
由 [R03](R03-contact-modular-bridge.md) (3) 的带余量 ALT 与 Hölder，
$\operatorname{tr}X_0^s\le m_0-c k^2\|E^{t/2}-F^{t/2}\|_2^2$，
而 $\operatorname{tr}W_0^t\le m_0$。故首式成立，且迹 Young 差给
$\|W_0^{t/2}-X_0^{s/2}\|_2^2\lesssim\sigma^2d$。
再用 R03 (4)，将 $X_0$ 与 $R\otimes E^K$ 比，
代价至多 $O(l R_{22}+k R_{12})\|E^{t/2}-F^{t/2}\|_2^2
=O((b\sigma^2+k^2)Ld)=O(\sigma^2 d)$，得第二式。
此推导不含 $1/z$ 的损失。

写 $Z=C-kE,\ \Lambda=Q-lE$。由 (5) 得
$$
 \begin{split}
 &\|Z\|_t^t+\|\Lambda\|_t^t\lesssim\sigma^2d,\qquad
 \|Z E^{(t-2)/2}\|_2^2\lesssim b d,\qquad
 \|Z^* E^{(t-2)/2}\|_2^2\lesssim\sigma^2d.                         \tag{6}
 \end{split}
$$
事实上迹 $t$ 次幂在 $H_0\otimes E$ 到 $W_0$ 的一阶余差由 (5)
控制（双谱基中两个标量二阶差可比）。该余差同时控制差的 $t$ 次幂和
$\|(W_0-H_0\otimes E)(H_0^{(t-2)/2}\otimes E^{(t-2)/2})\|_2^2$；
前者由中点 Clarkson，后者逐谱对比较。取块列时分别损失
$(H_0^{2-t})_{22}\lesssim b^{2-t}$ 与
$(H_0^{2-t})_{11}\lesssim1+k^2 b^{2-t}\lesssim1$，即得 (6)。
两侧顺序不可交换。

## 3. 大斜率列的相位必须一起控制

记 $A=E^{K/2}$，再对斜率 $r$ 的**整列**右乘同一酉矩阵，使
$G=A_r=E_r^{K/2}$；仍写 $B=B_r$，**不**假设 $B$ 是正阵。
用 [L08k](L08k-dominant-row.md) (2) 的一阶余差
$$
 \mathfrak b(Y)=\operatorname{tr}|Y|^q-1-q\langle EA,Y-A\rangle .
$$
置 $a=\mathfrak b(G)$、$w=\mathfrak b(B)$。由 (4) 及双谱基标量比较，
$$
 a\asymp\|E_r^{t/2}-E^{t/2}\|_2^2\asymp f_1\le r^2d .
$$
我们证明
$$
                             w=o(d/b).                             \tag{7}
$$
由左 Gram 的切平面差
$\mathfrak k(Y)=\mathfrak b(Y)-(q/2)\operatorname{tr}E(Y-A)(Y-A)^*$，
有 $\mathfrak k(G)\gtrsim a,\ \mathfrak k(B)\ge0$，
故
$$
 1-\langle G,EB\rangle
 =[\mathfrak k(G)+\mathfrak k(B)]/q
                   +\tfrac12\operatorname{tr}E(G-B)(G-B)^*
 \gtrsim a+w .
$$
同样由 (5) 有 $\mathfrak b(B_z)\lesssim Ld$。于是 (3)、(6) 给
$$
 |\langle A,Z A\rangle|
 \lesssim z d+k Ld+\sigma\sqrt{d\cdot Ld}\lesssim k Ld :
$$
将右端 $A$ 先换为 $B_z$，配对主项是
$k+zd-k\langle A,E B_z\rangle$，换回代价使用 (6) 的最后一式。
具体地，配 $\langle A,Z(B_z-A)\rangle$ 将 $A=E^{(t-2)/2}E^{1/2}$
分开，把 $E^{1/2}$ 循环到另一因子右侧即可。
在 $k+rd_r=\langle G,CB\rangle$ 中，
只取其下界 $k$。把 $\langle G,Z B\rangle$ 在 $(A,A)$ 展开，
两个一次项用 (6) 和 $\mathfrak b$ 支配的两侧 $E$ 权，
双差项用 Hölder 指数 $t,q,q$，得
$$
 k(a+w)\lesssim k Ld+\sqrt{b d a}+\sigma\sqrt{d w}
                                +(\sigma^2d)^\alpha(aw)^{(1-\alpha)/2}.
$$
Young 吸收含 $w$ 的项得
$$
 w\lesssim d\left[L+\sqrt b\,r/k+
           \left(\frac{\sigma^{2\alpha}r^{1-\alpha}}k\right)^{2/(1+\alpha)}
                  \right].
$$
乘 $b$ 后首两项趋零；最后一项用
$\sigma^{2\alpha}=b^{1-\alpha},\ r\le k/b,\ k\ge b^{t/2}$，
乘 $b$ 后至多 $b k^{-2\alpha/(1+\alpha)}\le b^{\alpha/(1+\alpha)}$。
故得 (7)。这里没有把两条列的最佳相位独立改成同一相位。

## 4. 上槽的半三角估计

令 $K_1=S-E_r$。将 $E_r$ 对角化，行列谱值为 $x,y$。
由自伴性，只须对 $x\le y$ 的半三角求和。由 (3) 得
$$
 K_1 E_r^{K/2}
       =-r\{(C-kE_r)E_r^{K/2}+C(B-G)\}.
$$
在该半三角把分量模平方乘 $y^{-1}$。第一项直接给右权 $y^{t-2}$；
第二项用 $y^{-1}\le x^{-1}$，由 $W_0\succeq0,\ S\preceq(1+kr)E_r$
得 $C^* E_r^\dagger C\preceq(1+kr)Q$。在 $x=0$ 时 $S,C$ 的相应行
以及 $K_1$ 的整行皆为零，不需要除零。因此
$$
 \operatorname{tr}K_1^2 E_r^{t-2}
 \lesssim r^2\left(\|(C-kE_r)E_r^{(t-2)/2}\|_2^2
                      +(1+kr)\operatorname{tr}Q(B-G)(B-G)^*\right).
$$
两项括号内都是 $o(d)$。第一项中先用 (6)，再由 $E_r^t\preceq2E^t+2(E_r^{t/2}-E^{t/2})^2$
和 L08k (3) 所用的分数幂差界直接得到平方估计：
$$
 \|Z E_r^{(t-2)/2}\|_2^2
 \lesssim b d+(\sigma^2d)^{2/t}a^{(t-2)/t}=o(d).
$$
换去 $kE$ 另花 $O(k^2 a)$（双谱基比较）。
第二项写 $Q=lE+\Lambda$，至多
$O(b(a+w)+(\sigma^2d)^\alpha (a+w)^{1-\alpha})=o(d)$，由 (7)。
于是
$$
 \operatorname{tr}K_1^2 E_r^{t-2}+\|K_1\|_t^t=o(r^2d).                \tag{8}
$$
最后一项来自 $-E_r\preceq K_1\preceq kr E_r$：
在 $K_1$ 的谱基逐单位向量 $e$ 用
$|\lambda_e|^{t-2}\le\langle e,E_r e\rangle^{t-2}
\le\langle e,E_r^{t-2}e\rangle$，再乘 $\lambda_e^2$ 求和。这里用 $t\ge3$。

## 5. 消去两射线之间的二阶项

记 $\rho=1-z/r\in(0,1)$。对 $K_2=Q-lF_r$，由 $\|Q\|_t\le l$、
$\operatorname{tr}Q F_r^K=l-d_r$，迹 Young 差给
$$
       \operatorname{tr}K_2^2 F_r^{t-2}\lesssim l d_r,\qquad
                          \|K_2\|_t^t\lesssim l^{t-1}d_r .
$$
使用 L12a (12) 证明中的双谱基估计：对于 $D_1=E_r,D_2=F_r$，
$D'_1=E_z,D'_2=F_z$，
$$
 \begin{aligned}
  |{\cal R}_i|&:=|\operatorname{tr}K_i((D_i)^K-(D'_i)^K)|\\
     &\lesssim f_i^{1/2}(\operatorname{tr}K_i^2 D_i^{t-2})^{1/2}
                          +\|K_i\|_t f_i^{1-1/t}.
 \end{aligned}
$$
这里 $(D'_i)^t\preceq 2D_i^t+2((D'_i)^{t/2}-D_i^{t/2})^2$
可把第二个权换回第一个；余项指数严格大于 $1/2$。
由 (3)–(4)、(8) 得
$$
 \begin{aligned}
 z^2 d-r^2 d_r &= f_1+o(r^2 d)\rho ,\\
 d-d_r&=l f_2+o(d+d_r)\rho=o(d+d_r)\rho .
 \end{aligned}
$$
第二式使用 $f_2\le (r/k)d\rho^2$，故各误差相对系数至多常数乘
$\sqrt{lr/k}+(lr/k)^{1-1/t}=o(1)$。因此 $d_r=d+o(d)\rho$。
代入首行，左侧至多 $-(1-o(1))r^2d\rho$，但 $f_1\ge0$，矛盾。
即使两射线极接近也不损失相对间隔。两接触命题得证。

## 6. 非条件锚与实际剩余范围

先设 (1) 下三条独立列、至少两条双正。因梯度与原表相差同一可逆变换，
其射线两两不同。由 [R06](R06-short-gradient-reserve.md)，
$m\asymp\sigma$、梯度余弦 $h_g\asymp v/\sigma$ 且离 $1$ 一致有距，
$m^{q-2}(1+n_-)\lesssim b(1+\sigma/v)=o(1)$。若长行梯度非负，
则 R06 的剩余质量 $d_{\rm res}-h_g^2$ 离零，直接矛盾。
故第三列必上负，记其归一坐标 $(x_-,y_-)$；此处各列统一用
$(x_j,y_j)=h^{-K/2}V_j$，所以 $\sum (x_j,y_j)(x_j,y_j)^\top=R$。
由原表非负，$|x_-|\le k y_-$。于是正列的长轴平方质量为 $1+o(1)$，
正交叉质量 $J=R_{12}+|x_-|y_-\sim k$。故较小斜率 $z\le C k$，
而最大斜率 $r\gtrsim k/b$ 由前面已证的两接触命题得出。
又 $x_r y_r\le y_r^2/r\lesssim b\sigma^2/k=o(k)$，
所以 $z\sim k\sim v$，且 $x_r^2\to0$。

最后的 $y_r^2=o(\sigma^2)$ **不是**从交叉小量推出的。
独立用 R06 (5) 得非负上槽部分 $\|\widetilde b-h_g a\|_2=o(1)$，
其中 $a,\widetilde b$ 已按行长归一。较大正斜率列的
$a_r=x_r/\sqrt{R_{11}}\to0$，于是 $y_r/\sqrt{R_{22}}\to0$，给出 (2) 末式。
当 $v\asymp\sigma$，R06 的集中本身还给出一条 $z\asymp v$ 的正锚；
当 $v=o(\sigma)$，这里是先用 $J\sim k$ 与斜率门槛再得 $z\sim v$，
没有把 $\ell^2$ 的 $o(1)$ 偷换为 $o(h_g)$。

以上是必要形状，不是排除全部小谱比。常数不主张对 $p\uparrow2$ 一致。

