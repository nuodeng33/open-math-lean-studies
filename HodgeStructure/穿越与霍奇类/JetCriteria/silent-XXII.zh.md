# 放开全部尖点和奇异参数，仍无法越过同一份有理来源检验

**独立工作手证，待复核。** 接 [XXI](./silent-XXI.zh.md) 与主册 W1380–1383。现在 $Y\to T$ 为任意有限满射，$T$ 为任意复射影概形，$Y$ 约化，态射在拓扑上为同胚、所有剩余域相同。允许 $Y$ 奇异、可约和没有代数数模型。记
$$
 \mathcal N_X(T,Y)=\{x\in K_0(X\times T):\
           x|_{X\times Y}=0\ \text{于整群},\
           \operatorname{ch}^-(x)=0\ \text{于 }HN_0(X\times T/\mathbb Q)\}.
$$
本页积均在复数上取，微分及循环的底另记。$D_X$ 为 $F^p H^{2p}_{\rm dR}(X/\mathbb C)$ 中对 $\nabla_{\mathbb C/k}$ 稳定的最大复子空间，$k=\overline{\mathbb Q}$。由 W1381，它等于在函数域递降所得 $D$ 扩到 $\mathbb C$。记 $\mathrm{pr}$ 为向 $\operatorname{gr}^p_F$ 的投影。

**统一上界。** 对任何上述 $T,Y$ 有
$$
       R_p(\mathcal N_X(T,Y))\ \subseteq\
              \mathrm{pr}(D_X)\otimes_{\mathbb C}U(T,Y).            \tag{1}
$$
即使选参数时允许同时利用 $X$ 和目标的全部信息，(1) 仍然成立。

**有理输入的反向。** 给定贝蒂有理 $(p,p)$ 类 $e$，以下三件事等价。

1. $\mathrm{pr}(e)$ 是任意有限份 $R_p(x_j)$ 沿各自的参数因子取复线性泛函后相加所得，各 $x_j\in\mathcal N_X(T_j,Y_j)$。
2. 可以只用 XXI 中预选的同一张代数数椭圆曲线捏点及同一整核完成 1。
3. $e$ 来自某张代数数模型上的有理霍奇类，沿态射拉回。

由 (1)、XXI 与 W1381 直接得此等价。这里仍须证明任一有理霍奇类都有上述来源，并须在代数数模型上解决代数循环存在性。

## 一　任何光滑辅助簇上的周期

取任意光滑复射影簇 $B$，允许不连通。若
$$
  \beta_B\in HP_1(X\times B/\mathbb Q),\qquad
                        \beta_B\mapsto0\text{ 于 }HC_{-1}(X\times B/\mathbb Q),
$$
则转到复数底后，权 $p+1$ 中上同调次数 $(2p,1)$ 的 Künneth 投影 $\gamma$ 满足
$$
              \gamma\in D_X\otimes_{\mathbb C} H^1_{\rm dR}(B/\mathbb C).
                                                                     \tag{2}
$$
用 XXI 第二节的单权计算于光滑的整个 $X\times B$，绝对周期有 $F^{p+1}$ 中的闭提升。由 W1380 或高斯–马宁联络的定义，复数底像在 $F^{p+1}$ 且水平。投影到次数 $(2p,1)$ 仍如此，因 Künneth 由两次拉回与杯积给出，与联络相容，并为滤过直和。这里没有在 $k$ 上把两份并非独立的复簇作外积。$H^1(B)$ 上滤过至多一，故
$$
     F^{p+1}\big(H^{2p}(X)\otimes H^1(B)\big)
                         \subseteq F^p H^{2p}(X)\otimes H^1(B).
$$
将 $\gamma$ 视为 $H^1(B)^\vee\to H^{2p}(X)$ 的映射。它水平，像是 $F^p$ 中的子联络，故在 $D_X$ 内，证明 (2)。

## 二　奇异参数的图上一次不能补回差额

取 $f:B\to Y$ 为各不可约分量光滑射影解消的不交并。解析拓扑下有单射
$$
   H^1(Y,\mathbb C)\ \longrightarrow\
                        H^1(B,\mathbb C)\oplus H^1(Y,\mathcal O_Y).       \tag{3}
$$
第二箭头由常数函数给出。为避免对奇异 $Y$ 的滤过比较提出额外条件，直接核对。

记 $Q_c=f_*\mathbb C_B/\mathbb C_Y$，$Q_o=f_*\mathcal O_B/\mathcal O_Y$，后式用 $Y$ 约化。自然映射 $Q_c\to Q_o$ 单射。确实，若局部常数函数是下方全纯函数的拉回，它在每条纤维上取同一个值。该函数于是降为局部常数，因为 $f$ 适当满，局部常数在紧纤维附近可取同一个值，缩小底邻域即可。现在 (3) 第一箭头的核由 $H^0(Q_c)$ 的连接给出，用到 $H^1(Y,f_*\mathbb C_B)\to H^1(B,\mathbb C)$ 单射。若它在结构层中也归零，则该截面在 $Q_o$ 中来自 $H^0(B,\mathcal O_B)$。后者逐连通分量均为常数，故在 $Q_c$ 中也来自 $H^0(B,\mathbb C)$，连接已零。这给 (3)。

## 三　先忘掉整相对信息作计算，再由一次单射恢复

取 $x\in\mathcal N_X(T,Y)$，按 XXI 第一节取相对 $z$、绝对 $\beta_T$，并拉到 $\beta_Y$。绝对 $HC_{-1}$ 中 $z_T$ 是 $\beta_T$ 的像，$\beta_Y$ 投向绝对 $HC_{-1}$ 为零。这里的每步只用 W1382–1383 已验证的有限满射下降与周期三角。

任取消去 $\mathrm{pr}(D_X)$ 的复线性泛函 $\nu$，按 W1382 在复底对 $X$ 作纯 $(p,p)$ 收缩，并取参数的周期权一。$\beta_T,\beta_Y,\beta_B$ 依次给出一枚常数层一次类和它在 $Y,B$ 上的拉回。$Y$ 侧在结构层中为零，因为收缩与到普通循环的投影相容。$B$ 侧为零，由 (2) 及 $\nu$ 的选取。具体地，$X$ 的其它次数不贡献，$D_X\subset F^p$ 中只有 $\mathrm{pr}$ 可有贡献。按 (3)，$Y$ 侧常数层一次已为零。由 $Y\to T$ 是同胚，$T$ 侧也零。

末次投到 $H^1(T,\mathcal O_T)$ 得 $\nu$ 对 $z_T$ 的同一收缩。其值即 $\nu$ 对 $R_p(x)$ 的收缩，因 $HC_{-1}^{(0)}(T,Y;\mathbb C)\to H^1(T,\mathcal O_T)$ 单射。于是每个这样的 $\nu$ 都消去 $R_p(x)$，得 (1)。
