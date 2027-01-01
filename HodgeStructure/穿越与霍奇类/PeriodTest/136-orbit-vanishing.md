# 仿射约化群作用的闭轨道附近，一次读数由代数类控制

这一组工作手证（136–138）尝试沿 134 的实际丛方向给出正结论。预期应用是只须 $\epsilon=0$ 时的原簇丛为 Gieseker 半稳定，无须实际分裂，无须令全部一次箭头消失。这里的论证使用负循环陈特征的自然性，特意保留作用群胚的箭头。若只在参数空间的普通上同调群上逐点计算，会抹掉需要检测的自同构。

## 1　抽取一份可作用于群胚的陈特征

固定光滑连通复射影簇 $B$。取
$$
 \lambda:H^p(B,\Omega_B^p)\longrightarrow\mathbb C,\qquad
                          \lambda(A^p_\mathbb C(B))=0 .
$$
所有循环理论在本页均以 $\mathbb C$ 为底。对任一有限型复概形 $T$（也允许以下使用的单纯概形，取逐层对象的同伦总化）有自然复合
$$
 K(B\times T)\xrightarrow{{\rm ch}^-} HN(B\times T)
                         \xrightarrow{\lambda_B} HN(T)
                         \longrightarrow R\Gamma(T,\Omega_T^1)[1].   \tag{1}
$$
末箭头先忘到 Hochschild，再取一次普通微分，记复合为 $\theta$。在 $K_0$ 上取值于 $H^1(T,\Omega_T^1)$，在 $K_1$ 上取值于 $H^0(T,\Omega_T^1)$。作为固定 $B$ 的参数操作，(1) 保持限制、Zariski Mayer–Vietoris 边界及沿单纯闭路取一次项。构造细节如下。

用带圆作用的复形，等价地用混合复形。Hochschild 的外乘给出
$$
             HH(B)\otimes HH(T)\ \simeq\ HH(B\times T).
$$
对仿射由 Hochschild 链的 Künneth 及循环外乘得到，等价性可忘圆作用后核对。再对两边的有限仿射覆盖作 Zariski 下降。这里实际只要逐个普通概形用该式，随后对复合取单纯总化。$B$ 光滑，HKR 将其混合复形写成形式的层上同调复形，Connes 算子是 $d$。用 Dolbeault 模型可令 $\lambda_B$ 是投到 $(p,p)$ 后与一份代表 $\lambda$ 的闭 $(b-p,b-p)$ 调和形式相乘积分，$b=\dim B$。该泛函杀掉内部微分及 Connes 算子，故为到平凡混合复形 $\mathbb C$ 的态射。代数 Čech 模型先沿解析化比较到各全纯微分丛的 Dolbeault 消解，分次拟同构来自适当情形的 GAGA，且都与外微分相容。这样 $\lambda_B$ 在 $HN,HP,HC$ 三份复形上同时定义，所用态射并非只对 $HH_0(B)$ 作线性选择。可参见 [Bals 的有理圆作用与混合复形、HKR 相容性，第 2 节](https://arxiv.org/pdf/2301.03112#page=3)，[Pridham 论 Goodwillie–Jones 自然变换，第 1.1 节](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/semiregularity-as-a-consequence-of-goodwillies-theorem/55DF5CE99F505568873324358305F82D)。

特别对 $T=2C$，$C$ 为 133 的二次曲线，(1) 的值限系数到 $C$，再取辅助反号坐标，即为 $\lambda(j_p)$。事实上把 $HH(B\times T)$ 投到两边的普通微分项时，外乘正是微分形式的外积，用 $1/q!$ 归一化。可在多项式解消上先作 HKR，再投到普通微分。底 $B$ 的分次只留形式和上同调次数均为 $p$，正对应第 $p+1$ 陈特征中的这一分量。此处只用 $K_0$ 的普通阿蒂亚–陈特征比较。

## 2　支撑在闭轨道的每个有限邻域

令 $R$ 为带复线性约化群 $G$ 作用的有限型概形，$O$ 是其中一条**仿射**闭轨道，$S$ 是该闭轨道的任一 $G$ 稳定有限幂零加厚。$S$ 仍为仿射。记
$$
              T_\bullet=S\times G^\bullet
$$
为作用群胚的神经。$B\times R$ 上给一份 $G$ 等变相干层 $\mathcal U$，它在 $R$ 上平坦，且为完美对象。则其限制给出一份兼容的单纯 $K$ 类，包括由线性化给出的同构和高阶相容性，取到每一级普通概形的 $\operatorname{Perf}\to K$ 后同伦总化。主张
$$
                    \boxed{\quad\theta(\mathcal U|_{T_\bullet})=0.\quad} \tag{2}
$$
不要求 $R$ 或 $S$ 约化。

先看 $\lambda_B{\rm ch}^-$ 在 $HP_0(T_\bullet)$ 的像。逐层由周期循环同调幂零不变性，可以去掉 $S$ 的幂零结构，参见 [Bhatt 的完备比较 4.27](https://arxiv.org/pdf/1207.6193) 与 [Bals 定理 1.2](https://arxiv.org/pdf/2301.03112#page=2)。逐层的等价给同伦总化等价。设 $H=G_o$ 为 $o\in O$ 的稳定子。在约化神经上，将周期类拉回
$$
                     H^\bullet\longrightarrow O\times G^\bullet
$$
是等价检测。理由是两边各层均光滑，周期理论化为各移位 de Rham 复形的乘积。对每一移位用复代数 de Rham 比较和单纯奇异上同调。右边的实现计算 $EG\times_G (G/H)\simeq EG/H$，左边计算 $BH$，该映射为同伦等价。也可用 $G\to O$ 在解析拓扑局部有截面的事实核对。乘积与同伦极限交换。

在 $o$ 上，$\mathcal U_o$ 是 $H$ 作用的 $B$ 上相干层，$H$ 对 $B$ 平凡。$H$ 为约化群，由仿射齐性空间的 Matsushima 判据。将等变层按 $H$ 的不可约表示分解为 $W_\nu\boxtimes \rho_\nu$ 的有限和。具体对充分高扭及其生成截面作等型分解，系数层相干且由光滑性完美。每份外积在 $B$ 上的周期陈特征经 $\lambda_B$ 为零，因为 $W_\nu$ 的第 $p$ 陈特征为代数方向。由陈特征乘法性，这证明所需周期类为零。

最后在每一单纯层使用标准混合复形三角 $CC^-\to CC^{\rm per}\to CC[2]$（同调下标时第三项第 $n$ 次群为 $HC_{n-2}$），再作同伦总化。同伦极限保持这个有限三角，不需断言同伦极限与 $CC$ 中的无限直接和交换。由 $HN_0(T_\bullet)\to HP_0(T_\bullet)$ 的核来自 $HC_{-1}(T_\bullet)$，其投到一次普通微分的值只可能来自
$$
                H^1(T_\bullet,\mathcal O)\xrightarrow{d}
                              H^1(T_\bullet,\Omega^1).
$$
可以直接在混合复形中只投出 $0,1$ 次普通微分。内部微分为零，Connes 算子为外微分，周期正合列的连接到 Hochschild 后即 $B$，一次分量只使用零次。因为每层仿射，$H^1(T_\bullet,\mathcal O)$ 正是有理 $G$ 模 $\mathcal O(S)$ 的一次群上同调，即取不变量函子的第一右导。特征零约化群线性可约，故该群为零。由此得 (2)。

关键是 $HP$ 中只能先把**非滤过**的类退到闭轨道。删去幂零元后再直接断言 $HN$ 类也为零并不合法。本节仅以仿射闭轨道及约化群消去一次普通分量。
