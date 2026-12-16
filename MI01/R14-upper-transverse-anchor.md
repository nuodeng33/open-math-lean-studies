# R14：上界主方向接触的双向横量锚

**范围。** 设 $4\le q\le Q_0<\infty$，$K=q-1,\ s=q/K,\ p=2s$。固定任意两个有限输出维数，列数及相容列宽任意，考虑 [G04](G04-global-extremal-pencils.md) 的严格全局上界极大值。以下把 [R05](R05-cancelled-kernel.md) 所需的两个形状量从**上界**接触推出，不使用低指的带符号 Euler 条件。若有三条独立标量列外积，结论为：当 $r$ 充分小时，必有
$$
                       v<C_0 \sigma .                              \tag{1}
$$
阈值和 $C_0$ 只依赖 $Q_0$，不声称其有效数值。此处 $r$ 是标量 $H$ 的谱比，$v^2$ 是第二行在最大谱点的权，$\sigma^2=r^{q-1}$。小角 $v=O(\sigma)$ 另议。经典，未 Lean。

## 1. 找同一个方向、同一个形状

设 $V=C_p(T)$，取整体尺度使 $S=VV^\top$ 的最大谱值为一。写
$$
 \gamma=\|TT^*\|_s/\|S\|_s>1,\quad X=TT^*/\gamma,\quad A=X^{1/K},
 \quad H=S^{1/K},\quad U=A^{q/2}.
$$
由严格性 $H\succ0,\ H_{12}>0$，交换行可置
$$
 h=(u,v)^\top,\quad e=(v,-u)^\top,\quad u\ge v>0,\quad
 H=hh^\top+r ee^\top,\quad
 S=hh^\top+\sigma^2 ee^\top,\quad T_0=H^{q/2}=hh^\top+\tau ee^\top,\quad
 \sigma=r^{K/2},\quad\tau=r^{q/2}.
$$
这里 $0<r<1$，$u^2+v^2=1$。用 [U04](U04-three-column-curvature.md) 的 $\mathcal C,\mathcal D_q$ 记号，记 $\Delta=\mathcal C(A)-\mathcal C(H)>0$。有 $\operatorname{tr}U^2=1+\tau^2$ 及两行对应质量相同，均与整体归一化选择相容。以下取 $r$ 小、$v\ge C_*\sigma$，$C_*$ 为足够大的固定常数，置
$$
                              L=\sigma^2\Delta/v^2 .
$$
所有 $O(\cdot),\lesssim$ 仅允许依赖 $Q_0$。

对各标量列 $(a_j,b_j)^\top$，混合列令 $z_j=b_j/a_j$；沿用 G04 与 [U05](U05-cross-gap.md) 的归一化接触阵 $J_j$，有
$$
 \gamma H-J_j=g_j
        \begin{pmatrix} z_j&-1\\-1&1/z_j\end{pmatrix},\quad
 g_j\ge0,\quad \sum_{a_jb_j>0}a_j b_j g_j=\gamma\Delta .
$$
交叉质量 $\sum a_j b_j=uv(1-\sigma^2)\gtrsim v$，且
$\sum_{a_jb_j>0}a_j b_j(uz_j-v)^2/z_j\le e^\top S e=\sigma^2$。
按交叉质量取平均，两误差各用四倍均值作阈值，选到**同一**混合列满足
$$
 g_j\lesssim\Delta/v,\qquad (uz_j-v)^2/z_j\lesssim\sigma^2/v.          \tag{2}
$$
这里 $\gamma\le2$ 由分行三角比较。由 $(x-1)^2/x$ 的两端增长，$z_j\asymp v$。因此
$$
 h^\top J_jh\ge 1-O(L),\qquad e^\top J_je\ge r-O(\Delta/v^2),
 \qquad \operatorname{tr}S J_j\ge 1+\tau^2-O(L).                      \tag{3}
$$
纯轴列不必接触这个混合列，第二个平均不等式已把它们的非负贡献舍去。

记选中列的归一两行左 Gram 为 $M,N\succeq0$，$\operatorname{tr}M^s=\operatorname{tr}N^s=1$。如 [R03 §1](R03-contact-modular-bridge.md)，只为接触测试可补零至同维、用另选的最优交叉酉及行内酉变换，使对 $i=h,e$ 有
$$
 F_i=\binom{i_1\sqrt M}{i_2\sqrt N},\quad
 U_i=F_i F_i^*,\qquad \operatorname{tr}A U_i=i^\top J_j i.
$$
并不改变原极值的谱量，也不是在补零后另取全局极值。

## 2. 三点平方距离

令 $X_0=U_h+\sigma^2 U_e,\ X_*=S\otimes M,\ Z=M^{s/2}$。按 R03 的三线 ALT 式 (3)，
$$
  \operatorname{tr}X_0^s\le1+\tau^2
       -(s-1)\,u^2v^2(1-\tau)^2
            \|M^{s/2}-N^{s/2}\|_2^2 .
$$
此处下标 $2$ 表示 Hilbert–Schmidt 范数；将 R03 的迹一版本同乘 $1+\tau^2$ 即得。又由 (3)，$\operatorname{tr}A X_0\ge1+\tau^2-O(L)$。以
$$
 \mathcal B(Y,B)=\operatorname{tr}\left[Y^s/s-B^s/s-B^{s-1}(Y-B)\right]
$$
记迹幂 Bregman 差。它在正半定锥上与 $\|Y^{s/2}-B^{s/2}\|_2^2$ 双向可比：在两谱基按重叠模方计权，标量比由零端、无穷端、重合点二阶展开及紧性给出，因 $s$ 在 $(1,2)$ 内的紧集。故
$$
 \epsilon:=\|M^{s/2}-N^{s/2}\|_2^2\lesssim L/v^2,\qquad
 \|X_0^{s/2}-U\|_2^2\lesssim L.                                      \tag{4}
$$
事实上 $\mathcal B(X_0,X)\ge0$ 同时给出第一式所需的 $\operatorname{tr}X_0^s$ 下界。

另一方面，$A_*:=X_*^{s-1}=H\otimes M^{s-1}$，
$$
 \operatorname{tr}A_*X_0=
 S_{11}H_{11}+S_{22}H_{22}\operatorname{tr}M^{s-1}N
      +2S_{12}H_{12}\operatorname{tr}M^{s-1/2}N^{1/2}.
$$
两迹因子与一之差的绝对值均 $\lesssim\epsilon$，由 R03 §2 的双谱算几差。其权满足 $S_{22}H_{22}\le v^2+\sigma^2\lesssim v^2,\ S_{12}H_{12}\le v^2$。于是 $\mathcal B(X_0,X_*)\lesssim L$，再用 (4) 和三角不等式得
$$
 \boxed{\ \|U-T_0\otimes Z\|_2^2\lesssim L,\qquad
           \mathcal B(X_*,X)\lesssim L. \ }                          \tag{5}
$$

## 3. 分别替换主、横两项，不能只开一次平方根

为控制一阶项，需要 $\operatorname{tr}(ee^\top\otimes I)U^2-\tau^2=O(L)$，单独 (5) 并不够。先说明对任意正半定 $Y,B,D$，
$$
                  \mathcal B(Y+D,B+D)\le\mathcal B(Y,B).              \tag{6}
$$
把 $D$ 改成 $xD$，先给 $Y,B$ 同加 $\varepsilon I$。对 $x$ 求导为
$\operatorname{tr}D[f(Y+xD)-f(B+xD)-Df_{B+xD}(Y-B)]$，
其中 $f(y)=y^{s-1}$，这里把已正则化的两个基点仍写成 $Y,B$。确切地在 $G=B+xD$ 的谱基中，$Df_G$ 按项乘实对称差商 $[g_i,g_j]f$，故 $\operatorname{tr}(Df_G[D])(Y-B)=\operatorname{tr}D\,Df_G[Y-B]$；其余两项按迹幂求导。因为 $0<s-1<1$，$f$ 算子凹，括号半负定；亦可由正权 $y/(y+z)$ 积分看出。积分后令 $\varepsilon\downarrow0$，只用 $f$ 连续。这处理奇异支撑，不要求两个核相同。

记 $P_i=ii^\top\otimes I,\ V_i=ii^\top\otimes M,\ a_h=1,\ a_e=\sigma^2$，$E_i=a_i(U_i-V_i)$。分别在 (6) 取
$$
 (Y,B,D)=(U_h,V_h,\sigma^2 V_e)
        \quad\text{或}\quad
         (\sigma^2 U_e,\sigma^2 V_e,V_h).
$$
于是 $B+D=X_*$ 且 $Y+D=X_*+E_i$。由 $F_i^* F_i=i_1^2 M+i_2^2 N$，有 $\operatorname{tr} U_i^s\le1$，且
$$
 \operatorname{tr}V_i^{s-1} U_i
 = i_1^4+i_2^4\operatorname{tr}M^{s-1}N+
                  2i_1^2 i_2^2\operatorname{tr}M^{s-1/2}N^{1/2}
 \ge1-O(i_2^2\epsilon).
$$
所以
$$
 \mathcal B(X_*+E_i,X_*)\le a_i^s\mathcal B(U_i,V_i)
                    \lesssim a_i^s i_2^2\epsilon\lesssim L,
$$
末步用主项的 $v^2$ 或横项的 $\sigma^{2s}=\tau^2\le v^2$。又 $\operatorname{tr}A_* E_i=O(L)$：在 $i$ 方向由上一迹式误差至多 $O(a_i i_2^2\epsilon)$；在另一正交方向 $j$，$V_j^{s-1}$ 配 $U_i$ 的迹为
$$
 (uv)^2\big[1+\operatorname{tr}M^{s-1}N
                         -2\operatorname{tr} M^{s-1/2}N^{1/2}\big]
             =O(v^2\epsilon),
$$
且 $A_*=V_h^{s-1}+r V_e^{s-1}$。由于 $a_e=\sigma^2\le v^2$，两项均够。

据此 $\operatorname{tr}[(X_*+E_i)^s-X_*^s]/s\le O(L)$。对 $A=X^{s-1}$ 用迹幂的切平面（即 $\mathcal B(X_*+E_i,X)\ge0$），再由 (5) 得
$$
 \operatorname{tr}A E_i
      \le\operatorname{tr}[(X_*+E_i)^s-X_*^s]/s
                       +\mathcal B(X_*,X)\lesssim L .
$$
与 (3) 合用，便有 $\operatorname{tr}A V_h\ge1-O(L)$、
$\operatorname{tr}A V_e\ge r-O(L/\sigma^2)$。各自先用 Schatten Hölder 再用标量谱 Jensen 得
$$
         \operatorname{tr}P_i A^q\ge \operatorname{tr}(P_i A P_i)^q
                                      \ge (\operatorname{tr} A V_i)^q .
$$
取幂函数在 $1,r$ 的切线，后者一阶导数为 $q\sigma^2$，因此两下界分别为 $1-O(L)$、$\tau^2-O(L)$，即使横向迹的下估计为负也合法。迹和为 $1+\tau^2$，故
$$
              \boxed{\ |\operatorname{tr}P_e U^2-\tau^2|\lesssim L.\ } \tag{7}
$$

## 4. 与曲率相接

[R05 §§2–4](R05-cancelled-kernel.md) 在获得该文 (3) 后只用以下输入：$U,T_0$ 的平方迹和单行质量相等，$Z\succeq0,\operatorname{tr} Z^2=1$，(5) 首式及 (7)。其中横量原写 $0\le\delta\lesssim L$，但在展开两个对角块时只用 $|\delta|\lesssim L$。不再用低指接触或生成 $U$ 的幂是何种来源。故换 $t\mapsto q,\ b\mapsto r$ 可原样得
$$
  |\mathcal D_q(A)-\mathcal D_q(H)-2\Delta|
      \le C(Q_0)(q-3)\big[(\sigma/v)^2+\sqrt r\big]\Delta .          \tag{8}
$$
为明确均匀性：令 $N_{ij}$ 为 $h,e$ 基下 $U-T_0\otimes Z$ 对 $Z$ 的实迹分量；由 (5)、(7) 及原行质量有 $|N_{hh}|+\tau|N_{ee}|+v|N_{he}|\lesssim L$。R05 (7)–(8) 的 $\rho=3/q$ 给出同一跨谱插值，最坏二次余项所含 $\tau^{\rho-2}v^2L=\sqrt r\,\Delta$；零谱用该文连续界，不假定最小正谱值。以上直到 (8) 均不要求三射线。最后若有独立三射线，则 U04 给 $\mathcal D_q(A)\le\mathcal D_q(H)$。先选 $C_0\ge C_*$ 足够大，再取 $r$ 足够小，使 (8) 在 $v\ge C_0\sigma$ 时右侧严格小于 $2\Delta$，与 $\Delta>0$ 冲突。这才得到 (1)。

**边界。** 本稿没有把 (8) 用于一般两列曲率符号；若两列另有 $\mathcal D_q(A)\le\mathcal D_q(H)$，才可同样排除。未把严格最坏点的小谱排除说成任意小谱输入都满足原比较。
