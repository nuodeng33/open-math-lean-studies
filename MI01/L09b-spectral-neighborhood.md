# L09b：主左谱线在内点时的全方向邻域，以及含负梯度的低指数子区

固定 $2<q\le3$，$p=q/(q-1)$，$\kappa>0$。写 $F(T)=\operatorname{tr}|T|^q$，$J_r(T)$ 表示在奇异值分解中把每个奇异值换成其 $r-1$ 次幂的梯度（不含系数 $r$），零仍为零。所有矩阵允许有限复矩形块；所有小常数仅依赖 $q,\kappa$，不依赖列数、块尺寸、秩或最小正列质量。

## 1. 两个结论

**A（上界）。** 非负非零两行实表 $V$ 的首奇异值归一为 $1$，次奇异值为 $\sigma$（单列时补零奇异值），首左单位奇异向量 $u$ 满足 $u_1,u_2\ge\kappa$。若 $\sigma\le\sigma_*$，则令 $I=\{(i,j):V_{ij}>0\}$，有
$$
 \Lambda_{ij}=J_q(V)_{ij}/V_{ij}^{q-1}>0\quad ((i,j)\in I),\qquad
 \boxed{\quad F(T)\le\sum_I\Lambda_{ij}F(T_{ij}) .\quad}\tag{1}
$$
这里 $T$ 在 $I$ 外为零，在 $I$ 内任意。取等恰为补零、分块行列酉变换后的 $V\otimes Y$。这允许方向任意的异常小列，包括纯轴，不要求逐项相对近似。取 $V$ 与实际块范数表成比例即给原上界。对偶为 $\|W\|_p^p\ge\sum_I\Lambda_{ij}^{1-p}\|W_{ij}\|_p^p$，$W$ 在 $I$ 外也任意。

**B（原下界，含部分有符号情形）。** 设 $C=C_p(T)=(\|T_{ij}\|_p)_{ij}$，同样把首奇异值归一为 $1$，次奇异值为 $r$，首左单位奇异向量 $u_i\ge\kappa$。设 $w=(-u_2,u_1)^t$，删去零列。若 $r^{p-1}\le\sigma_*$，且对 $V=J_p(C)$ 的每一条含**严格负项**的列满足
$$
 \boxed{\quad |w^t C_j|\le c_*\,r^{(2-p)/2}\,u^t C_j,\quad}\tag{2}
$$
则 $\|T\|_p\ge\|C\|_p$。若 $V\ge0$，没有 (2) 的额外约束。若 $r=0$，也无该约束。本结论不借用有符号比较的外部计算，且允许两条不同斜率的正列与一条真负梯度列共存。第 5 节解释其非空性和未覆盖范围。

下证可取严格正的 $\sigma_*,c_*$。主要工具为 [L09](L09-rank-one-uniform-columns.md) 的核心列相对亏量、[L08a](L08a-dominant-column.md) 的 Gram 准次可加与整包估计。未宣称对退化到轴的首左谱线有一致半径；也未将 (2) 移去。经典证明，未 Lean，不主张首创。

## 2. 统一标量分拆与核心列

设 $s=q/2,\ \beta=s-1,\ \tau=\sigma^{q-2}$。在 A 用其给定的 $V$，在 B 用 $V=J_p(C)$，此时 $\sigma=r^{p-1}$，$\tau=r^{2-p}$。两者都写成
$$
 V_j=u x_j+w y_j,\qquad
 \sum_j x_j^2=1,\quad\sum_j y_j^2=\sigma^2,\quad\sum_j x_j y_j=0,
 \qquad M=(VV^t)^\beta=uu^t+\tau ww^t .
$$
删除零列后 $x_j>0$：在 A 由非负性，在 B 因 $J_q(V)=C$，故 $x_j=u^t C_j$。又 $J_q(V)_j=MV_j=u x_j+\tau w y_j$。特别是 B 的条件 (2) 在 $\sigma>0$ 时即对含严格负项的列要求
$$
                     \tau y_j^2\le c_*^2 x_j^2 .\tag{3}
$$

取只依赖 $q,\kappa$ 的 $\eta>0$ 足够小，令 $G=\{j:|y_j|\le\eta x_j\}$，其余列归入 $E$。设
$$
 m^2=\sum_{j\in E}\|V_j\|_2^2\le(1+\eta^{-2})\sigma^2,\quad
 l^2=\sum_{j\in G} x_j^2\ge1-m^2 .
$$
把 $\sigma_*$ 取小使 $l\ge1/2$、$\tau\le1/2$。$G$ 中每列严格正，且 $V_G/l$ 在 $u(x_G/l)^t$ 的逐项相对 $\eta/\kappa$ 邻域。**先**选 $\eta$ 使 L09 适用，之后不再改变。$E$ 中非负列（含零槽）构成 $E_+$；其余为 $E_-$，在 A 中 $E_-=\varnothing$。由 $u_i\ge\kappa$，$M$ 的每一项都在两个正数之间，以后所有比较常数均只依赖 $q,\kappa$。

在 A 把各非零槽的实际输入写成 $V_{ij}W_{ij}$，零槽的形状 $W_{ij}$ 可任取。在 B 暂仅为 $G,E_+$ 中的各槽指定形状，在 $E_-$ 中按第 4 节的约定补全。以下分析的块阵写成 $U=(V_{ij}W_{ij})$。补零至共同方阶。先仅在 $G$ 对形状用 L09 §2 的锚列选取及酉变换，并把相同的两个左酉变换施于整行。得公共锚 $Y\succeq0$。对形状 $W$ 记
$$
 b_W=F(W)-F(Y)-q\operatorname{Re\,tr}Y^{q-1}(W-Y),\qquad
 \ell(H)=\operatorname{tr}Y^{q-2}HH^*,\qquad
 k_W=b_W-s\ell(W-Y).
$$
由 [L08](L08-triangular-stability.md) 式 (7) 及沿线段积分，$b_W\asymp F(W-Y)+\ell(W-Y)+\ell((W-Y)^*)$。由 L08a §2，$k_W\ge0$，且 $W\succeq0$ 时 $k_W\gtrsim b_W$。

写 $M_G=(V_G V_G^t)^\beta$，$B=U_G$，$A'=U_E$，$B_0=V_G\otimes Y$，$A'_0=V_E\otimes Y$。则 L09 式 (5)、(6) 及 §4 末尾的半亏量给
$$
 \sum_{j\in G,i} V_{ij}(M_G V_j)_i F(W_{ij})-F(B)
       \gtrsim D:=\sum_{j\in G,i} x_j^2 b_{W_{ij}}. \tag{4}
$$
确切地，归一表的亏量控制 L09 的 $\mathcal E$，进而控制 $D/l^2$；乘回 $l^q$，因 $l\ge1/2$ 得 (4)。此处不把 $M_G$ 误写成 $M$。

## 3. 合并核心与异常列

记 $\mathfrak D(P,Q)=\operatorname{tr}(P^s-Q^s-sQ^\beta(P-Q))$，
$\mathfrak D_B=\mathfrak D(BB^*,B_0B_0^*)$，$\mathfrak D_{A'}$ 同理。对列集 $K$ 和实对称矩阵 $N$ 记
$$
 C_K(N)=\sum_{j\in K,i} V_{ij}(NV_j)_i b_{W_{ij}}
  -s\operatorname{tr}(N\otimes Y^{q-2})(U_K-V_K\otimes Y)(U_K-V_K\otimes Y)^*.
$$
一阶项逐槽抵消，L08a 式 (6) 的代数恒等式给出
$$
 \Psi:=\sum_{i,j} V_{ij}(MV_j)_i F(W_{ij})-F(U)
 =C_G(M)+C_E(M)
 -\mathfrak D(BB^*+A'A'^*, B_0B_0^*+A'_0 A_0'^*).\tag{5}
$$
这一步允许 $V_{ij}$ 为负；例如逐槽线性项的系数来自 $J_q(V\otimes Y)_{ij}= (MV_j)_iY^{q-1}$ 与 $V_{ij}(W_{ij}-Y)$ 的配对，并没有对 $V_{ij}$ 取绝对值。

对核心单独使用 (5)，得 $C_G(M_G)-\mathfrak D_B\gtrsim D$。因 $\|V_j\|_2\lesssim x_j$ 在 $G$ 成立，$0\le\mathfrak D_B\le C_G(M_G)\lesssim D$。又 $0\preceq VV^t-V_G V_G^t\preceq m^2I$，分数幂算子单调及标量次可加给 $0\preceq M-M_G\preceq m^{q-2}I$。由 $s\ell(W-Y)\le b_W$ 和 $C_G$ 的定义，
$$
 |C_G(M)-C_G(M_G)|\lesssim m^{q-2}D .
$$
故先选定充分小的 $\theta>0$，再令 $\sigma_*$ 充分小，有
$$
                        C_G(M)-(1+\theta)\mathfrak D_B\gtrsim D. \tag{6}
$$

对 $E_+$ 中各列写 $a=V_{1j},d=V_{2j},X=W_{1j},Z=W_{2j}$，利用该列独立的右酉变换使较大槽的形状半正定，相等时任选。记 $\omega_i=V_{ij}(M V_j)_i\asymp V_{ij}x_j$，$c=ad M_{12}$。精确配方为
$$
 C_{\{j\}}(M)=\omega_1 k_X+\omega_2 k_Z+s c\,\ell(X-Z)
                       \gtrsim \omega_1 b_X+\omega_2 b_Z .
$$
的确，若 $a\ge d$，则 $\omega_2\lesssim c\le\omega_1$，$X\succeq0$，用 $\ell(Z-Y)\le2\ell(Z-X)+2\ell(X-Y)$ 即得；$a<d$ 交换角色，纯轴时只有一个正权。记所得右端之和为 $R_+$。

对 $E_-$ 施加如下**共同形状条件**：在第 2 节选定的两行基下，此列的两个形状相同，记为 $W_j$，再用各自的右酉变换使 $W_j\succeq0$。这不是对任意带负号的块表作比较；下一节将构造符合要求的对偶测试。由于 $V_j^t M V_j=x_j^2+\tau y_j^2$，直接有
$$
 C_{\{j\}}(M)=(x_j^2+\tau y_j^2)k_{W_j}\gtrsim x_j^2 b_{W_j},
 \qquad R_-:=\sum_{j\in E_-}x_j^2 b_{W_j}. \tag{7}
$$

由 L08a 式 (13) 的整包估计（只使用系数平方和及标量表算子范数，故允许符号）
$$
 \mathfrak D_{A'}
 \lesssim m^{q-2}\left(\sum_{j\in E_+,i}V_{ij}^2 b_{W_{ij}}
                     +\sum_{j\in E_-}(x_j^2+y_j^2)b_{W_j}\right)
 \lesssim (\tau+c_*^2)(R_++R_-). \tag{8}
$$
末步用 $m\lesssim\sigma$、$\omega_i\gtrsim V_{ij}^2$ 在 $E_+$ 成立，以及 (3) 在 $E_-$ 成立；若无负项，不需 $c_*^2$。含 $\eta$ 的常数已经固定，不依赖 $c_*,\theta,\sigma$。最后由 L08a 式 (3)，(5) 中减去的项至多
$(1+\theta)\mathfrak D_B+(1+\theta^{-1})\mathfrak D_{A'}$。依次取 $\theta$ 及 $\sigma_*,c_*$ 足够小，(6)–(8) 给出
$$
                            \Psi\gtrsim D+R_++R_-\ge0 .\tag{9}
$$

在 A，$\Psi$ 正是 (1) 的亏量，所有活跃槽都被正权控制，故取等迫所有活跃形状为 $Y$；反向由张量性。对偶同 L08 §5，在受限支撑上逐块作对偶。若 $\sigma=0$ 则 $E$ 为空，直接用 (4)。

## 4. 低指数：按核心基底补负槽

现在处理 B 的原始块表 $T$。在 $G,E_+$ 的每个正槽 $V_{ij}>0$，取 $T_{ij}$ 的单位 Schatten $q$ 对偶支撑 $W_{ij}$，使
$\operatorname{Re\,tr}W_{ij}^*T_{ij}=C_{ij}$。若某块为零可任取单位形状。先用第 2 节的核心锚列变换，**同时**变换 $T$ 和已选的形状；配对、范数均不变。

在每个 $E_-$ 列，必恰一正一负，因 $u^t V_j=x_j>0$。在**已经固定**的两行基下取正槽的单位对偶支撑，负槽照抄这一形状。这只对补零后的等阶块表作选择，负槽的支撑无须局限于补零前的子空间。再对 $T$ 和形状同步作该列的右酉变换使公共形状半正定，$E_+$ 也同步作 §3 的右变换。这样分析时的共同形状条件成立，而非预先对原表作任何行间对齐假设。

用 $U_{ij}=V_{ij}W_{ij}$，在 $V_{ij}=0$ 处取 $U_{ij}=0$。正槽配对取等，负槽由 Hölder 得 $\operatorname{Re\,tr}W_{ij}^*T_{ij}\le C_{ij}$，乘负数恰反向。于是
$$
 \operatorname{Re\,tr}U^*T\ge\sum_{ij}V_{ij}C_{ij}=\|C\|_p^p,
 \qquad
 \|U\|_q^q\le\sum_{ij}V_{ij}C_{ij}=\|C\|_p^p ,
$$
其中第二式用 (9) 及每个在用槽 $F(W_{ij})=1$。整阵 Hölder 即得 $\|T\|_p\ge\|C\|_p$。归一化前同理由齐次性成立。未将 $V$ 换成 $|V|$，也未要求负槽本身与其对偶支撑共线。

## 5. 非空性与剩余缺口

例如取 $u=(1,1)^t/\sqrt2$。令 $\sigma\downarrow0$，$\tau=\sigma^{q-2}$，$z=\sigma\tau^{1/4}$，取三列所对应的坐标行向量
$$
 x=(\sqrt{1-z^2}/\sqrt2,\sqrt{1-z^2}/\sqrt2,z),\quad
 y=\frac{\sigma}{\sqrt2}
  \left[(-z/\sqrt2,-z/\sqrt2,\sqrt{1-z^2})+(1,-1,0)/\sqrt2\right].
$$
则 $\|x\|_2=1,\|y\|_2=\sigma,x\cdot y=0$。置 $V=ux+wy$，$C=ux+\tau wy$，有 $J_p(C)=V$。前两列都是正且斜率不同；$y_3/x_3=\sqrt{1-z^2}/(\sqrt2\tau^{1/4})\to\infty$，第三列的 $V_{13}<0$，但 $\tau y_3^2/x_3^2\to0$，且 $C$ 仍逐项正。这种例子不由“梯度非负”直接给出。

若把 $z$ 改为 $\sigma\tau^{3/4}$，则原表第三列的相对偏离 $\tau y_3/x_3$ 仍趋零，但 $\tau y_3^2/x_3^2\to\infty$。因此仅靠上述整包吸收，**不能**把 B 宣称为与列质量无关的全方向低指数邻域。A 的结论则确实不限制小列方向。其他限制包括尚未统一到 $\kappa\to0$ 的谱邻域，以及大次奇异值区间。L09 内对称稳定性所用外部二维嵌入沿用 [Heinävaara](https://arxiv.org/abs/2310.03227)；未依赖任何外部 Signed 程序。
