# 从实际代数支撑加强到整个带参数关联上同调

本页加强第 62 页。沿用该页的 $X,\alpha,A,\mathscr B,\mathscr I,P,G,R$ 及全部假设，特别是 $X$ 维数 $m=2n$，$\delta=\dim\mathscr B_a<r$，例外在一般纤维内维数小于 $n$。则对一般 $a$
$$
                      \alpha|_{\mathscr I_a}=0
                        \quad\text{于 }H^m(\mathscr I_a,\mathbb Q).
                                                                     \tag{1}
$$
这里限制沿投影拉回，允许 $\mathscr I_a$ 奇异。于是对任一射影闭集 $Z\subset X$ 落在 $\mathscr I_a$ 的像中，$\alpha|_Z=0$，不再限于 $\dim Z=n$ 或一枚代数基本类。此为手证。

## 1　若一个拉回非零，就在总空间上找一份能与它配对的类

先记一个独立事实。对射影满射 $R'\to R$，两边皆复射影，$R$ 可奇异。从光滑射影簇向 $R$ 拉回的一份 $m$ 次类，若再拉到 $R'$ 为零，就在 $R$ 上已为零。因为这样的类属于权为 $m$ 的最上分次，准确地说它所在的子空间向该分次单射。射影满射在这一分次上拉回单射。后者是适当上同调下降谱序列应用权的直接结果。取增广 Čech 神经，第 $p$ 列在总次数 $m$ 中的群为
$H^{m-p}((R')^{\times_R(p+1)})$，当 $p>0$ 只含权至多 $m-1$。混合霍奇结构严格性给断言。等价地，先对 $R'$ 再取光滑射影解消，按 [Deligne 的混合霍奇理论](https://www.numdam.org/item/PMIHES_1974__44__5_0/) 计算。这里没有声称奇异 $R$ 的所有低权类都能拉回检出。

现在令 $T$ 光滑不可约，$\mathcal I\to T$ 射影，给定 $\mathcal I\to X$。可以缩小 $T$，取一次总空间分量的射影解消 $\mathcal R\to\mathcal I$，使 $\mathcal R\to T$ 光滑射影，各一般纤维上仍满。若要研究的开部在 $\mathcal I$ 内已经光滑，可要求在该处不动。若 $\alpha$ 在此开底的一枚纤维上限制非零，则按前段，它到某个 $\mathcal R_t$ 的拉回仍非零。去掉无关分量，写 $\dim\mathcal R_t=d\ge n$。

存在
$$
          \beta\in W_{2d-m}H^{2d-m}(\mathcal R,\mathbb Q)
                 \quad\text{使}\quad
              \int_{\mathcal R_t}\alpha\,\beta_t\ne0.                 \tag{2}
$$
例如在纤维的硬 Lefschetz 直和分解中，非零不变量 $\alpha|_{\mathcal R_t}$ 的正交极化配对非退化于固定部分。具体用相对丰沛类的本原分解给极化，所有分解在局部系统上平坦。固定部分是纯有理子霍奇结构，按 [全局不变环定理](https://www.imo.universite-paris-saclay.fr/~francois.charles/AH.pdf#page=21) 它来自 $\mathcal R$ 的任一光滑射影紧化。故可取另一固定向量，极化配对非零；沿极化和 Poincaré 对偶的平坦同构把它送到 $2d-m$ 次，仍为固定向量。再用同一定理将它提升到紧化，再限回 $\mathcal R$，得到 (2)。不要求 $\beta$ 是代数类。若纤维不连通，按分量直和给极化或先作有限 étale 换底。

缩小时剩下的特例可分层处理。对原有一份射影族，先在不可约底稠密开部作上述操作，再在余下闭集的各分量上重复，Noether 归纳得有限分层。所以在以下应用中可以对每一份参数空间选择足够好的一般片。

## 2　辅助观测的上同调加强

对 $\mathscr I\to A$ 用上段。开部 $\mathscr I\setminus R$ 由第 62 页知是光滑的，解消取成在此为同构。一般纤维纯维 $d=m+\delta-r$，例外集不承载任何分量。要注意 (2) 在缩小的 $A$ 上取得。因为它来自光滑射影紧化，限制到开部后，仍来自未缩小前 $\mathscr I\setminus R$ 的上同调。理由是光滑开集间的最低权类来自任一光滑射影紧化，取未缩小前开集的紧化即可。若有多份分量，可用各自的直和。

$\mathscr I\setminus R$ 是 $X\times P\setminus R$ 上仿射丛。故 (2) 限制由 $X\times P\setminus R$ 的最低权类拉回，再次按最低权延拓，来自 $X\times P$。现在限制到一般 $a$，就得到第 62 页第 2 节所用的 $\gamma\in H^{2d-m}(X\times\mathscr B_a)$。在 $\mathscr I_a$ 上，解消的 $\beta_a$ 与基本类之 cap 推前，和 $\gamma$ 与基本类之 cap 之差，在 $\mathscr I_a\setminus R$ 上为零。差来自 $H_m(\mathscr I_a\cap R)=0$。因此 (2) 的非零配对必等于
$$
     \int_{X\times \mathscr B_a}
        \alpha\,\gamma\prod_i(c_1(L_i)+\eta_i)=0 ,
$$
矛盾。得 (1)。再对 $\mathscr I_a\to X$ 的射影像用第 1 节首段，得到像上的整个限制为零。

最后，若需对一整个向量空间同时断言，只须对有限基使用同一开部。应用于第 63 页的多重一次 K3 铅笔和高次一般原簇铅笔均有效。
