# 498　Friedlander–Mazur 普通对应在全部次数的混合霍奇相容性及射影参数解消

接主册 W1816、W1822。以下是对已有对应构造的直接推论，系数有理，不作优先权判断。$M$ 为任意复射影簇，$X$ 为光滑复射影簇。给定 Chow 对应 $f:M\to C_{s,d}(X)$，可按原文容许连续代数映射，即从半正规化给出的态射。

记取证据如下。

* [Friedlander–Mazur, Correspondence homomorphisms for singular varieties, pp.719–723](https://www.numdam.org/item/10.5802/aif.1415.pdf#page=18)，下记 FM。命题 3.2 以同调及悬置表述对应，3.3 把它写成两张零循环表之差。定理 3.4 在光滑参数上比较通常的对偶及对应作用，推论 3.5 给最低权比较。
* [Friedlander, Filtrations on Algebraic Cycles and Homology, Corollary 1.4(b) 的证明](https://dornsife.usc.edu/ericmfriedlander/wp-content/uploads/sites/233/2023/06/5.pdf#page=7) 明言固定次数的代数悬置逆乘充分大整数由连续代数映射表示，所据为 [Algebraic cycles, Chow varieties, and Lawson homology, Prop. 3.5](https://www.numdam.org/item/CM_1991__77_1_55_0.pdf)。该文 [定理 2.4 前及其证明，印刷页 14–15](https://dornsife.usc.edu/ericmfriedlander/wp-content/uploads/sites/233/2023/06/5.pdf#page=14) 直接给 $j+1$ 次悬置的 $\nu_e$ 是连续代数映射，合悬置与乘 $e$ 代数同伦。取 $j=r=s$ 即如下化到点表用的映射。

## 一　普通对应的全部像都可从任一解消上取到

对一切 $j$，有混合霍奇结构态射
$$
                    \Phi_f:H_j(M)(s)\to H_{j+2s}(X).               \tag{1}
$$
扭转按 $H_{2s}(\mathbf P^s)=\mathbf Q(s)$。连续代数映射也给有理混合霍奇结构态射，因半正规化是代数态射且在复解析底空间上为同胚，由严格性其同调同构的逆仍保混合霍奇结构。

先证零循环。$X^a\to\operatorname{Sym}^a X$ 在有理同调满射，因有限群商的有理上同调是原上同调的不变部。后一事实可由有限映射的适当换底及群平均投影直接得到。复合这一满射与 $\operatorname{Sym}^a X$ 的恒等点表对应，按 FM 命题 3.2 的自然性及定理 3.4，正是全部坐标投影诱导的同调映射之和。光滑参数 $X^a$ 上的关联循环是这些图之和，含重数。故由满射的混合霍奇严格性，恒等点表也是混合霍奇结构态射。预合任意 $M$ 上的点表即得 $s=0$。

若 $s>0$，FM 命题 3.3 在同调上给
$$
          \Phi_f(c)=
           (\Phi_{g_{e+1}}-\Phi_{g_e})(c\times[\mathbf P^s]),
          \qquad g_e:M\times\mathbf P^s\longrightarrow C_{0,de}(X)
$$
其中先作 $f$ 与点的射影 join，再用原文的悬置逆代表。全是连续代数映射，故按前段与 Künneth 即得 (1)。

也可只用有理系数直接取一份倍数。在固定起始次数上做 $s+1$ 次单悬置逆，每步按前引推论 1.4(b) 的证明选一个充分大的乘数，先施一步再按其输出次数选下一步。进入循环拓扑群后，这份复合与总乘数倍的逆悬置同伦。FM 命题 3.2 最后用的转移 $\tau$ 对循环群上的乘数 $m$ 满足 $\tau\circ[m]_* = m\tau$，因为它是先用 Dold–Thom 作外层线性化，再按内层加法展平。按单个点生成元看，展平前先将内点乘 $m$ 和展平后乘 $m$ 相同。因此得到总乘数倍的 (1) 为混合霍奇结构态射，除以总乘数即可。

因 $X$ 光滑射影，靶纯重 $-j-2s$。由严格性
$$
           \operatorname{im}\Phi_f=\Phi_f(W_{-j}H_j(M)).
$$
对任一逐分量解消 $\pi:\tilde M\to M$，由 [Deligne, Théorie de Hodge III, Prop. 8.2.5](https://www.numdam.org/item/PMIHES_1974__44__5_0.pdf#page=36) 对偶，$W_{-j}H_j(M)=\pi_* H_j(\tilde M)$。故
$$
                  \operatorname{im}\Phi_f=\operatorname{im}\Phi_{f\pi}.
                                                                    \tag{2}
$$
这是一份固定 $f$ 的有理像等式。若 $X$ 也奇异，上述最后一步不能直接使用纯重。此处也未说$M$ 上每一普通同调类都能从解消上原样取得。

## 二　最小测试维数时的全体普通探针

沿主册 W1822，若 $p$ 是出现非零 $\alpha\in U^p$ 消去所有 $p$ 维代数循环的最小测试维数，则对每一 $0\le r<p$，任意射影 $M$ 及任意 Chow 对应 $f:M\to C_{p-r,d}(X)$ 均有
$$
                 \Phi_f^\vee\alpha=0\quad\text{于 }H^{2r}(M).
$$
按 (2) 可只测 $\tilde M$。其对偶由 FM 定理 3.4 是通常有理代数对应，故 W1822 的极化与最小性直接适用。这避开了在扫出集的 $p+j$ 维解消上需要余维 $j$ 的代数性的问题。

当 $j=2$ 为同调次数时，对固定 $f$ 的对偶二次类与 [独审 I](../JetCriteria/chow-current-I.zh.md) 的解消二次类相容，因为后者也是 FM 定理 3.4 的作用。特别是 $M$ 不可约以及输入来自纯类时，普通变换、帽积变换与解消后变换的非零性逐个等价。
