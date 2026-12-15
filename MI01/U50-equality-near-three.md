# U50：近 3 上界的全部等号，以及非负梯度对偶的等号

**结论。** 可以缩小 [U49](U49-upper-near-three.md) 的绝对常数 $\varepsilon>0$，使 $3-\varepsilon<p\le3$ 时，任意两行复矩形块表 $T$ 的上界取等恰由以下两种情况给出。记 $V=C_p(T),\ S=VV^T$。

* $S_{12}=0$：每个非零行内的所有非零格，按本格范数归一后的左 Gram 相同。两行不必具有相同形状。
* $S_{12}>0$：补零到共同方块尺寸并作逐块行、列酉变换后，$T=V\otimes Y$，其中 $Y\succeq0,\ \|Y\|_p=1$。

故无论哪一类，一处取等实际上使比较在**每个**有限指数 $r\ge1$ 取等。此为经典推导，不是整道 MI-01 的解，非 Lean。

## 1. 不经删列的接触与零亏量刚性

若 $S_{12}=0$，各列至多一个非零格，按两行分别取 Schatten $s=p/2>1$ 三角不等式；由严格凸性，取等条件正是结论第一条。包括零表和空行。以下设 $S_{12}>0$，且已取等。归一到 $\operatorname{tr}S^s=\operatorname{tr}Q^s=1,\ Q=TT^*$。

记 $q=s/(s-1),\ A=Q^{s-1},\ B=S^{s-1},\ P$ 为首行投影。因 U49 是任意列数上界，**原表**已是全局极大值，$\gamma=1$。可直接追加任意试探列，如 [G04](G04-global-extremal-pencils.md) §1 所证：对列 Gram $R$ 和其标量范数列 $v$，
$$
                  \operatorname{tr} A R\le v^TBv ,
$$
每个原列取等。于是 [U04](U04-three-column-curvature.md) §2 的交叉恒等式给
$$
 \Delta:=\operatorname{tr}PA(I-P)A^{q-1}
       -\operatorname{tr}PB(I-P)B^{q-1}
     =\sum_{v_{1j}v_{2j}>0} v_{1j}v_{2j}(f_j-B_{12})\ge0.           \tag{1}
$$
这里 $v_{ij}=V_{ij}$，$f_j$ 为该列归一交叉最优值。只用逐列接触及 $B-J_j\succeq0$，不使用严格违例时的严格正号；即使 $S$ 秩一也适用。

先证 $\Delta=0$ 足够。每个混合列的 $f_j=B_{12}$，故 $J_j=B$。在两条纯行轴上有 $\|A_{ii}\|_q\le B_{ii}$，混合列已使两式取等。因此包括所有纯列在内，每个活动格的左 Gram 在归一后都取到本行的同一 Hölder 等号；由严格凸性得到
$$
 T_{1j}T_{1j}^*=v_{1j}^2 M,\qquad T_{2j}T_{2j}^*=v_{2j}^2 N,\qquad
 \operatorname{tr}M^s=\operatorname{tr}N^s=1.
$$
选择一条混合列，补零到同维并如 [R03](R03-contact-modular-bridge.md) §1 选交叉最优酉、对第二行变基。于是
$$
 D=M\oplus N,\quad X_0=D^{1/2}(S\otimes I)D^{1/2},\qquad
 \operatorname{tr} A X_0=\operatorname{tr} B S=1 .
$$
R03 (3) 的三线证明给
$$
 1\le\operatorname{tr}X_0^s
 \le 1-\tfrac{s-1}2\|[D^{s/2},S^{s/2}\otimes I]\|_2^2.
$$
第一步为 Hölder；这里仅用代数归一化及三线式，零谱上一律取零，未用 R03 的非退化下限。因 $(S^{s/2})_{12}>0$，得 $M=N$，再由 Hölder 取等唯一性得 $Q=X_0=S\otimes M$。

这就还原了**全部原列**。以 $R_{ij}=T_{ij}/v_{ij}$ 表示活动形状，比较交叉块并取迹，得到
$$
 \sum_{v_{1j}v_{2j}>0}v_{1j}v_{2j}\|R_{1j}-R_{2j}\|_2^2
   = 2S_{12}\operatorname{tr} M-2\operatorname{Re\,tr}Q_{12}=0.
$$
故每个混合列的两个形状相同；再按列用右酉变换把共同形状或纯槽形状化为 $Y=\sqrt M$，得结论。

## 2. 严格交叉亏量假设下的列数处理

以下反设 $\Delta>0$。若只有一条非零标量射线，则 $S$ 秩一，首左奇异向量两分量严格正。[L09b](L09b-spectral-neighborhood.md) 的定理 A 在次奇异值为零处直接给共同张量等号（也可取该稿 §3 的零异常包证明），与 $\Delta>0$ 矛盾。因此 $S\succ0$。

若有三条外积线性无关的射线，则直接在原表上用 U04 §3，其他权保持为一，不需删列。于是
$$
 \mathcal D_q(A)\le\mathcal D_q(B),\qquad
 \mathcal D_s(Q)\ge\mathcal D_s(S).                                 \tag{2}
$$
若没有，则只有两条非零射线：二阶非负列的三个不同斜率给独立的外积，有限斜率时由 Vandermonde，看作无穷斜率的纯下轴可直接展开。

两射线情形中，各选一条实际代表，放大该列使其标量外积等于同射线外积之和，删去同射线余列。标量 $S$ 不变，令新 Gram 为 $Q'$。逐列接触给 $\operatorname{tr}A Q'=\operatorname{tr}BS=1$，而 U49 给 $\|Q'\|_s\le1$，所以 $Q'=Q$。特别 $\Delta$ 完全不变。这一步只从两列导出矛盾，绝不由某个代表满足共同张量直接推回原表。

## 3. 两列的排除

若 $p<3$ 任意接近 3 仍有这类等号，沿序列 $p\uparrow3$ 考察第 2 节的两列代表。首先可使用 [R03b](R03b-compact-scalar-interior.md) 的紧化证明：该稿每个端点上界都带刚性。具体地，短行或短列用 [L08k](L08k-dominant-row.md) (15) 之后的正余量，秩一附近用 L09b (9)，近对角用 [L06b](L06b-dimension-free-diagonal.md) (1) 与 [L06](L06-diagonal-hessian.md) 的取等，三正一零用 [L08](L08-triangular-stability.md) (2)，相应的常数统一性见 [R03a](R03a-uniform-mismatch.md) §§1–2 与 R03b §§1–2。两列代表有 $S\succ0,\ S_{12}>0$，不能是对角表；若为共同张量则 $\Delta=0$。因此四槽及行列式绝对值均一致离零。

在这个非退化紧集，R03 (7) 的证明及 [U07](U07-two-column-curvature.md) (1) 的普通分摊给
$$
 2\Delta+O((q-3)\Delta)
 =\mathcal D_q(A)-\mathcal D_q(B)
 \le 2(g_{\rm mis}/S_{12})^2\Delta .                               \tag{3}
$$
这里 R03 的推导只需接触、行质量及 $\Delta>0$；U07 §3 只需各项 $\eta_j\ge0$，不使用除以 $\eta_j$ 的优化分摊。故极限满足 U49 §1 的失配下界。U48 中 $\zeta=0,\ m=1$，其余假设照旧，特别
$$
 D_2\le3\Delta+o(\Delta),\qquad F(x)\ge3(x-1)^2\Delta+o(\Delta).
$$
U49 §§2–4 的精确角匹配及测试并未用 $\gamma>1$，故仍产生
$(x_*-1)^2\le\theta_*<(x_*-1)^2$ 的矛盾。

若 $p=3$，不需紧性。出现一条纯列则按 L08 §1 三角等号刚性（任意固定正对角比，(4) 两积分为正）已排除。否则四槽皆正。R03 的核恒等式给 $\mathcal D_3(A)-\mathcal D_3(B)=2\Delta$，(3) 去掉余项成立。两端伸缩之差为准确的三次多项式，常数及一次项为零，故按 U48 §5 有 $D_1+D_2=3\Delta,\ F(x)=(x-1)^2(xD_1+D_2)$。直接用 U49 的 $q=3$ 匹配角即得同一矛盾。

## 4. 三射线：用严格 Fourier 核处理压缩取等

$p=3$ 时 (2) 与 $\mathcal D_3(A)-\mathcal D_3(B)=2\Delta>0$ 已矛盾。若仍有等号序列 $p\uparrow3$，短行与近秩一如第 3 节排除（两定理均不限列数），故 $S$ 小大谱比沿子列有严格正极限。$S_{12}$ 若一致离零则 R03 (7) 已与 (2) 矛盾。剩下 $S_{12}\to0$。

按 [R02](R02-compression-potentials.md) 及 R03a §4 取未修正的切势，即 R03a 中 $\rho=0$。两侧压缩不等式现在只知道 $U_\pm(Q)\le U_\pm(S)$，故不能直接使用 R02 §6 的严格性。其余证明照旧：小大谱比极限为 1 时用两分支，在 $(0,1)$ 时短行的大谱权趋零，用负号分支。于是 R02 (4)、(6)、(8) 的从上、下两界必须全部取等，特别：

1. 对角概率测度 $\nu_j$ 都是参考二点分布 $\nu_0$ 在谱值上乘某个 $\xi_j\ge0$ 的伸缩；按 R02 归一化的行质量，$\sum_j\xi_j^s=1$。
2. R02 (6) 第一式的所有异向量项都取零。实际上 R02 §2 的 Fourier 密度可要求**处处严格正**，因为被减项与第一项之比一致为 $o(1)$。对任意两条不同的该行基向量 $e_i,e_j$，令 $u_\lambda=\langle e_i,E_\lambda e_j\rangle$，$E_\lambda$ 是 $Q$ 的谱投影，按不同谱值合并，且 $\sum_\lambda\lambda u_\lambda=0$。其二次型取零迫
$$
 \sum_{\lambda>0} u_\lambda\,\lambda^{s/2}
              \exp\!\big(i\omega\log(\lambda)/2\big)=0
 \quad(\omega\in\mathbb R).
$$
连续性及严格正密度给逐点恒零，在零求导用 Vandermonde 得 $u_\lambda=0$ 于每个正谱值，零谱项再由正交性消失。

因此 $PQP$ 与 $P Q^{s-1}P$ 在这组基中同时为对角阵，此处 $P$ 可换成较短行。写
$$
 \mathcal C(A)=\operatorname{tr}P Q^s-
              \operatorname{tr}\big((PQP)(P Q^{s-1}P)\big).
$$
由两条性质代入，按 R02 的共同尺度计算，该量恰为 $\sum_j\xi_j^s\mathcal C(B)=\mathcal C(B)$。这与 (1) 的严格正号矛盾。由此获得与尺寸无关的等号邻域；反向验证共同张量与正交行结构直接。

## 5. 非负梯度一侧

令 $p'=p/(p-1)$，$C=C_{p'}(W)$。若 $D=J_{p'}(C)$ 逐项非负，则相应的原下界成立，且等号分类同第 1 节的两种情形，以 $C$ 代 $V$、$p'$ 代 $p$。

事实上，将每个非零块的单位 Schatten $p$ 对偶形状乘 $D_{ij}$；零块处若需正范数则任选对应单位形状。得 $C_p(U)=D$，且
$$
 \|C\|_{p'}^{p'}=\operatorname{Re\,tr}U^*W
 \le\|U\|_p\|W\|_{p'}
 \le\|D\|_p\|W\|_{p'}=\|C\|_{p'}^{p'-1}\|W\|_{p'}.
$$
非零表取等时，上界与整阵 Hölder 同时取等，故 $W=J_p(U)$（范数固定了比例）。若 $C$ 有混合列，则 $D$ 也有，否则 $C=J_p(D)$ 仍为两行不交支撑。上界等号给 $U=D\otimes Y$，于是 $W=C\otimes Y^{p-1}$，均在相同补零与酉变换下。无混合列时可直接由逐行 Schatten $p'/2$ 正半定反三角及其取等得出；亦可由 $U$ 的分行共同左 Gram 和 $W=J_p(U)$ 逐行相乘，得出同一条件。零表显然。**不处理一般含负梯度输入。**
