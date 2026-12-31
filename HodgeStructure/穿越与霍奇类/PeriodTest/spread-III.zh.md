# 很一般截面的独立复核 III　用参数和极化的互补切片拿回常数项

沿用 I、II。完整关联簇 $\mathcal Y$ 光滑射影，$p:\mathcal Y\to X$ 为 $\mathbb P^{a-1}$ 丛，另一投影 $\pi:\mathcal Y\to S$。记 $t=\pi^*c_1(\mathcal O_S(1))$，$h=c_1(L)$。$D$ 是 $D_U$ 在 $\mathcal Y$ 中的闭包，维数 $\le a+b$。

## 一　闭部的支撑类

由 II，$p^*\lambda|_{\mathcal Y_U}$ 支撑于 $D_U$。它在 $H^M(\mathcal Y_U)$ 中是最低权。有支撑对偶将 $H^M_{D_U}(\mathcal Y_U)$ 识别为相应的 Borel–Moore 同调并扭转。权严格性允许对这一最低权类取同一权的有支撑原像，且支撑群没有更低权。令 $N=\dim\mathcal Y=M+a-1$。在 $H^{BM}_{2N-M}(D_U)$ 上是最低权 $-(2N-M)$。由开闭正合列
$$
 H_{2N-M}(D)\to H^{BM}_{2N-M}(D_U)
                        \to H_{2N-M-1}(D\setminus D_U),
$$
最右端的权至少为 $-(2N-M)+1$，故取所需最低权时中间由左端满射。于是可以取
$$
             z\in H^M(\mathcal Y),\qquad
             z|_{\mathcal Y_U}=p^*\lambda|_{\mathcal Y_U},
                     \qquad \operatorname{supp} z\subseteq D.
$$
这里的支撑指开补集上限制为零。若 $b=n-1$，所需同调正是 $D$ 可达的最高次数，直接由实际不可约分量给出，不需要解消。

## 二　任一非空开部保留全部中次常数项

断言
$$
                p^*:H^M(X)\longrightarrow H^M(\mathcal Y_U)
                              \quad\text{单射}.
 \tag{1}
$$
取一般直线 $\ell\subset S$，使其与 $U$ 有交，且是 Lefschetz 铅笔。令 $C$ 为光滑基轴，$P=\mathcal Y_\ell=\operatorname{Bl}_C X$，$\rho:P\to X$，$f:P\to\ell$。若 $\xi$ 在 (1) 中消失，则 $\rho^*\xi$ 支撑于有限个被删纤维。每个光滑纤维 $Y_s$ 的 $H_M$ 给出的 Gysin 像由 $H^{M-2}(Y_s)$ 决定，该群由 $X$ 限制满射。单节点纤维的 $H_M$ 也由平滑化特化满射。事实上唯一消失球在附近光滑纤维中非零，故 Milnor 同调正合列中可能的余核为零。在 $K_X\otimes L$ 无基点时，用一枚在节点不消失的顶形式除以局部方程，留数在球上的积分首项为非零常数乘 $t^{M/2-1}$ 即可检验消失球非零。于是各被删纤维的像都由同一类公式给出，得到
$$
                      \rho^*\xi=f^*[\mathrm{pt}]\cup\rho^*\eta
                      \quad\text{某个 }\eta\in H^{M-2}(X).
$$
限制到例外除子 $C\times\ell$。左端来自 $C$，右端是 $\eta|_C$ 乘参数点的类。这两个 Künneth 项独立，所以 $\eta|_C=0$。弱 Lefschetz 两次给 $\eta=0$，从而 $\xi=0$。这里不能在推到 $X$ 之后才删出一枚环境幂，因为那将遇到尚未证明代数的逆 Lefschetz 算子。

## 三　参数和极化的互补切片

用射影丛公式唯一写
$$
            z=\sum_{j=0}^{a-1}t^j p^*\gamma_j .
$$
令 $U$ 在一张仿射图中，所以 $t|_{\mathcal Y_U}=0$。由 (1) 得 $\gamma_0=\lambda$。在 $X\times S$ 中 $\mathcal Y$ 的类为 $h+t$，故
$$
       p_*t^{a-1}=1,\qquad p_*t^a=h,\qquad t^{a+1}=0 .
$$
补记 $\gamma_a=0$。对每个 $0\le k\le a-1$，有
$$
     p_*(z\,t^{a-1-k})=\gamma_k+h\gamma_{k+1}
                                \in H^{M-2k}(X).
$$
因为 $j<k$ 时参数次数不够，$j>k+1$ 时参数幂超过 $a$，只余两项。于是逐项相消给
$$
    \boxed{\qquad\lambda=\sum_{k=0}^{a-1}
             (-h)^k\,p_*(z\,t^{a-1-k}).\qquad} \tag{2}
$$
每一项的次数都是 $M$，$k>n$ 时推前本身已经为零。作为检验，$p_*(zt^a)=h\gamma_0$ 属于 $M+2$ 次，不能用它读出 $\gamma_1$。

对第 $k$ 项，先以一般参数 $\mathbb P^{k+1}$ 实现 $t^{a-1-k}$。杯积支撑落在两份支撑的交，故切出的维数至多 $a+b-(a-1-k)=b+1+k$。垂直分量要么避开，要么符合相同维数界。因 $p$ 适当，推前支撑在该切片的闭像上。再于 $X$ 上交 $k$ 枚一般 $L$ 除子，实现 $h^k$，支撑维数降至至多 $b+1$。所有切片可同时取一般位置，有限并给 I 的 (1)。这个降维对任意有支撑的上同调类适用，不要求 $z$ 是循环类。

当 $b=n-1$，公式 (2) 的各项都直接由代数循环给出。$b=n$ 时，已获维数至多 $n+1$ 的支撑。其射影解消的同调给出全部最低权，纯霍奇结构分裂将有理 $(n,n)$ 类提升到有理 $(1,1)$ 或常数，仍给实际有理代数实现。$b=M-2$ 时得到真闭支撑。这个证明不要求任意 Hodge 类都有 I 中 (2) 所需的有理混合霍奇提升。
