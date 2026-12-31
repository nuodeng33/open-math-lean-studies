# 厚化检验 V　三层只给普通微分坐标，也能逼出紧化上的霍奇原像

用 III、IV 及主线 W1243 的普通读数，现可将对完整过滤类的假设降为一项普通坐标。取 $X,n,p,k,K,W,\theta,q$ 如 IV，$N=\dim W=n+6$，$B\subset W$ 一份充分高次的光滑截面，$E_m^i$ 是 $W,mB$ 在过滤 $F^q$ 的群，$i=2q$。给定
$$
                         a\in H^p(X,\Omega_X^p).
$$
这里仍在有限生成域上作绝对微分，最后换到 $\mathbb C$。下列条件等价。

1. $a$ 是某份 $\nabla_{K/k}$ 水平向量 $x\in F^p H_{\rm dR}^{2p}(X/K)$ 的第 $p$ 个 Hodge 坐标。
2. 存在 $\eta\in E_3^i$，其给出的 $H^q(B,\Omega_W^q|_B)$ 普通坐标为 $(a\boxtimes\theta)|_B$，且它在 $E_2^i$ 的像具有第一阶绝对提升。

尤其，若实际 $\xi\in K_0(3B)\otimes\mathbb Q$ 的第 $q$ 个陈特征在 $H^q(B,\Omega_W^q|_B)$ 的普通读数为指定的 $(a\boxtimes\theta)|_B$，则第一项成立。没有预设该陈特征在三层的过滤类必须与某份指定相对过滤类相等，甚至没有预设它在三层已由环境给出。

## 一　只要三层给过滤代表，二层就有环境原像

若 $i=N+s\ge N$，则 $q-s=n-p+3\ge3$，故 II 的判据给
$$
                 \operatorname{im}(E_3^i\to E_2^i)
                                =\operatorname{im} r^i_{2,q}.
$$
若 $i\le N-2$，同样结论成立。确实紧支撑 $H_c^{i+1}(W\setminus B)$ 在低于 $N$ 次时为零，低次核 $D_m$ 在次数 $i$ 也消失，故 I 中纤维 $K_q$ 的 $i+1$ 次群消失。若 $i=N-1$，则 $\mathbb H^N(K_q)$ 在三层为 $F^{3q}H_c^N(W\setminus B)=0$，因为 $N=2q+1<3q$。于是这时第三层已经全部来自环境。所有情形都可以取
$$
                 y\in F^q H^i_{\rm dR}(W/K),\qquad
                        r^i_{2,q}(y)=\eta|_{2B}.
$$

过滤复形到第 $q$ 份关联分次、再到普通外幂的映射，与从三层向二层及从 $W$ 向二层相容。二层微分模 $B$ 系数就是 $\Omega_W^q|_B$。因此 $y$ 的普通坐标与 $a\boxtimes\theta$ 给相同的 $H^q(B,\Omega_W^q|_B)$ 类。因 $q<N$，W1243 的 Serre 消失给环境普通坐标单射。故两者在环境普通坐标上就相等。

## 二　取回水平向量并分清有理提升

由条件 2 的第一阶绝对提升，III 及 IV 第一节给 $\nabla y\in\Omega^1_{K/k}\otimes F^{n+4}H^{2q}(W)$，包括它本身为零的情形。置
$$
                     x=\operatorname{pr}_{X*}(y\cup h_1^3).
$$
该算子过滤净降三，故 $\nabla x=0$，且 $x$ 的第 $p$ 个 Hodge 坐标为 $a$。这证明 2 推出 1。反向用 IV 中从单值不变空间取回绝对过滤向量的证明，再与 $\theta$ 外积并限制到三层即可。

若 $a$ 原本是有理霍奇向量 $\lambda$ 的 $(p,p)$ 坐标，这里的 $x$ 未必就是 $\lambda$ 的完整 de Rham 向量。它可能相差一份 $F^{p+1}$。然而仍有以下可证结论。取 IV 的铺开及其光滑射影紧化 $\overline{\mathcal X}$，令
$$
      T=\operatorname{im}\big(H^{2p}(\overline{\mathcal X},\mathbb Q)
                                      \to H^{2p}(X,\mathbb Q)\big).
$$
这是有理子霍奇结构。由于 $x$ 水平，$x$ 的整个复向量属于 $T_\mathbb C$。因此其纯 $(p,p)$ 分量也属于 $T_\mathbb C$。该分量就是 $\lambda$，所以 $\lambda\in T$。按极化分裂，有一枚**有理霍奇类**在定义于 $k$ 的光滑射影紧化上限制为 $\lambda$。这个结论不依赖声称 $\lambda$ 已经是水平 de Rham 向量，也没有声称它已绝对霍奇。

若普通读数只在二层由一份 K 类给出，上述证明缺少进入 $\operatorname{im}(E_3^i\to E_2^i)$ 的保证，II 已证明此像在相关中次情形可能为严格子空间。并且即使有三层实际读数，最后仍需在紧化上构造一份代数原像。
