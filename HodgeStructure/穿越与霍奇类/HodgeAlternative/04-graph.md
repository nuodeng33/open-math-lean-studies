# 反辛图把扭曲曲面平方中的唯一剩余读数变成单位

取复射影 K3 曲面 S，令 $T_S=\operatorname{NS}(S)^\perp$，$X=S^{[2]}$。假设

* S 有双正则自同构 f，在 $H^{2,0}(S)$ 上作用为 $-1$。不要求 f 阶有限。
* $\operatorname{End}_{\mathrm{Hdg}}(T_{S,\mathbb Q})$ 中自伴部分全为标量。

**结论。** 对任意 $\alpha\in\operatorname{Br}(X)$，代数同扭虚类在 $K^0_{\rm top}(X,\alpha)$ 的整霍奇部分上的余核只有二幂挠。若 $\alpha$ 的阶为奇数，满射在整数上成立。

还有一条不经过希尔伯特平方的结论。任取 $\beta\in\operatorname{Br}(S)$，在 $S\times S$ 上用同号扭曲 $\beta\boxplus\beta$。其每个整拓扑霍奇 K 类，只要超越张量为自伴，就已经有同扭**整**代数虚类实现。若整个超越自同态域为有理数域，这个条件自动满足。

## 一　曲面上的整格

写 $\beta=[B]$，用一份拓扑解扭。按 [Hotchkiss 第四节及定理 7.3](https://arxiv.org/pdf/2212.10638#page=31) 的读法，把 $K^0_{\rm top}(S,\beta)$ 通过
$$
                       v(x)=\operatorname{ch}(x)\sqrt{\operatorname{td}(S)}
$$
写为整 Mukai 格 $M=\mathbb Z\oplus H^2(S,\mathbb Z)\oplus\mathbb Z$，配对为 $(c,c')-rs'-r's$，其中三坐标为 $(r,c,s)$。霍奇分解取 $e^B$ 作用后的分解，即用 $e^{-B}v$ 检验。

上述整识别可直接看出。K3 的整上同调无挠且集中在偶数次，故拓扑 K 群按 Atiyah–Hirzebruch 过滤无奇部。线丛的一陈给全部整二次类，K3 交型偶，点及 $1+[\mathrm{pt}]=\sqrt{\operatorname{td}(S)}$ 又校准两端。因此 v 的像恰是所写的整格，它是幺模的。

记 $P=M\cap e^B(\mathbb Q\oplus\operatorname{NS}(S)_\mathbb Q\oplus\mathbb Q)$。这是本原子格，按上引曲面定理其全部元素都可由代数同扭类实现。具体地，取代表 $\beta$ 的有限 $\mu_n$ gerbe，在曲面的整霍奇 K 定理中取权一的直和项即可。其有理正交补由
$$
                    t\longmapsto (0,t,(B,t)),\qquad t\in T_{S,\mathbb Q}
$$
等距给出，记为 U。它是没有有理 $(1,1)$ 方向的霍奇结构。

## 二　两个因子为什么必须用同号

在平方上选来自两边的拓扑解扭。由拓扑 Künneth 公式，外积给出整同构
$$
         K^0_{\rm top}(S\times S,\beta\boxplus\beta)
                                \simeq M\otimes_\mathbb Z M .
$$
无奇群和挠群干扰。用两份 $e^{-B}$ 和乘法性的 Todd 平方根，整霍奇类对应于整张量中的霍奇张量。用 M 的配对将一边升指标，它在有理数上保 $P_\mathbb Q$ 与 U 的分解，交叉部分为零。

假设该张量在 U 上自伴，于是按假设它的作用为有理标量 $\lambda$。事实上 $\lambda\in\mathbb Z$，因为它保持 U 与 M 的交，这份整格秩非零。具体计算 $\lambda$ 时，只需把两份 $e^{-B}$ 作用后，在二次乘二次位置上按 $T_S$ 的两个输入求交。Mukai 配对在该位置正是普通交型，$P_\mathbb Q$ 在解扭后对两个超越输入均无贡献。

对角使两份相反扭曲相消。本题两侧扭曲同号，改取
$$
                         i:S\to S\times S,\qquad x\mapsto(x,f(x)).
$$
$f^\ast$ 在 $T_S$ 上为负恒等。确实它在全纯二式及其共轭上均为负恒等，故 $f^\ast+1$ 在 $T_S$ 上的像只可能是有理 $(1,1)$ 子结构，从而为零。于是
$$
                  i^\ast(\beta\boxplus\beta)=[B+f^\ast B]=0 .
$$
可取该拉回扭曲下的一条代数权一线丛，沿 i 推前得到同扭代数类。它在余维二的首项正是图的整基本类，不受解扭、Todd 类及所选线丛的影响。对两个超越输入的读数为
$$
                   \int_S t f^\ast t'=-(t,t').
$$
故图取得 $\lambda=-1$。

扣掉相应的整数倍图后，余项属于 $P_\mathbb Q\otimes P_\mathbb Q$。因为 P 是 M 的本原子格，其与 $M\otimes M$ 的相交恰为 $P\otimes P$。这里无须 P 关于 Mukai 型幺模，取普通自由群的补基即可。由第一节可逐项外积实现。这完成平方上的整结论。

## 三　有序二点上的吹起

用希尔伯特平方的标准图
$$
             S\times S\xleftarrow{\ \rho\ }\widetilde Z
                         =\operatorname{Bl}_\Delta(S\times S)
                          \xrightarrow{\ q\ }S^{[2]}=X .
$$
其中 q 为交换两点的商，是次数二的有限平坦态射。局部在对角的法坐标上，交换取负，吹起后商只需把例外方向的局部方程平方。记 $j:E=\mathbb P(T_S)\hookrightarrow\widetilde Z$ 为例外除子，$\pi:E\to S$ 为投影。

由[希尔伯特概形的二次标记](https://arxiv.org/pdf/2204.00516#page=31)，$H^2(X,\mathbb Z)=H^2(S,\mathbb Z)\perp\mathbb Z\delta$，$\delta$ 为半例外除子。S 侧的二次类 a 在 X 上的像记为 $\mu(a)$，则
$$
                     q^\ast\mu(a)=\rho^\ast(a_1+a_2).
$$
这是整类等式。可在去掉对角时先由对称和看出，另测例外射影直线，两边限制均为零，因为 $\mu(a)$ 来自对称积。故任意扭曲 $\alpha$ 均可写为 $[\mu(B)]$，并有
$$
                     q^\ast\alpha=\rho^\ast(\beta\boxplus\beta).
$$

比较时可保证两边的拓扑解扭严格一致。取 n 使 $nB$ 整，在两边用 $n\mu(B)$ 及两份 $nB$ 的有限 Kummer 类。上式的整等式约化模 n 后，由有限系数比较得到带状 gerbe 的代数等价。两份拓扑根的比为普通线丛，n 次幂一陈为零。吹起的二次整上同调无挠，故这个比在拓扑上平凡。因而可以在普通拓扑 K 中直接使用 q 和 $\rho$ 的拉回与推前公式。

取任意 $x\in\operatorname{Hdg}(K^0_{\rm top}(X,\alpha))$。则
$$
                     y=\rho_!q^\ast x
$$
为第二节的整霍奇类，并且在两轴交换下不变，因为交换提升到吹起，且 q 在该交换下不变。这里的推前是复定向拓扑 K 推前；在选定的相容解扭下，Riemann–Roch 和投影公式保证它保持霍奇性。因两因子均无奇 K 类，交换在 $M\otimes M$ 上即普通转置，所以在 U 上自伴。可用第二节给出 y 的整代数代表。

## 四　例外除子的整项

令 $z=q^\ast x-\rho^\ast y$。它为整霍奇类，且 $\rho_!z=0$，因为光滑中心的吹起有 $R\rho_\ast\mathcal O_{\widetilde Z}=\mathcal O_{S\times S}$。在 E 的补集上 $\rho$ 为同构，故 z 在其上消失。由拓扑 Thom 正合列和射影丛公式可写成
$$
             z=j_!\big(\pi^\ast a+\mathcal O_E(-1)\pi^\ast b\big),
                              \qquad a,b\in K^0_{\rm top}(S,2\beta).
$$

因 $\pi_!\mathcal O_E(-1)=0$，有 $\Delta_!a=0$。在拓扑解扭后再沿第一投影推前即得 $a=0$。又由 $N_{E/\widetilde Z}=\mathcal O_E(-1)$ 和自交公式，
$$
               j^\ast z=(\mathcal O_E(-1)-1)\pi^\ast b,\qquad
                              b=-\pi_! j^\ast z .
$$
故 b 本身是整霍奇类，仍由第一节给出同扭代数代表。得到 $q^\ast x$ 的整代数实现。

最后推回 X。有限平坦双覆盖有 $q_\ast\mathcal O_{\widetilde Z}=\mathcal O_X\oplus D$，其中 D 是反号线丛。故 $(1+D)x$ 已代数。$D-1$ 的五次幂在拓扑 K 中为零，由陈特征次数及整群无挠可知。于是用有限几何级数求逆，得到 x 在反演二之后可由同扭代数虚类实现。若 $\alpha$ 的阶为奇数，二处按[第 867 份](../867-用同扭系数逐层补齐六次与八次.md)可比较到平凡扭曲。平凡扭曲的整结论由[第 886 份](../886-半例外扭曲的一个整生成元来自二次幂.md)适用，因为 $\delta$ 在 X 上是实际除子。这样得到开头的全部断言。
