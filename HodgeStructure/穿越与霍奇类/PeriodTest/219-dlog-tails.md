# 每个系数只用一份外积，所有有限截断都可在实际盘上实现，仍没有一份共同实物

沿 [217](./217-dlog-series.md)–[218](./218-dlog-inverse.md)。仍固定 $k=\overline{\mathbb Q}$，$R=\mathbb C[[t]]$，$\Omega^a=\Omega^a_{\mathbb C/k}$。

## 一　哪些信息会在逐阶检查中丢失

每个 $\mathcal T_a$ 在 $t\Omega^a[[t]]$ 中都稠密。确实对 $j>0$，
$$
       \mathcal I\big(d(t^j c_0)\wedge dc_1\wedge\cdots\wedge dc_a\big)
                    =t^j c_0\,dc_1\wedge\cdots\wedge dc_a
                       \quad(c_i\in\mathbb C).
$$
因此 $\operatorname{im}\Delta$ 的 $t$ 进闭包恰是把 217 式 (2) 中 $\mathcal T_a$ 换成 $t\Omega^a[[t]]$，几何因子 $B_{p,a}$ 原样保留。固定一层时，主册 1409 的暂时高位已在从相容群限制时消失，故这里比较的是原 $K_1$ 群里的每个有限截断。

第一枚底域微分还能写得更直接，
$$
        \mathcal T_1=t\left\{\sum_{\nu=1}^N f_\nu\, d_{\mathbb C}g_\nu:
                           N<\infty,\ f_\nu,g_\nu\in R\right\}.       \tag{1}
$$
右边是 $t$ 乘实际代数微分模在逐系数微分里的像。确实
$$
    \mathcal I(df\wedge dg)=
       f d_{\mathbb C} g - f(0)d_{\mathbb C}g(0)
                      -d_{\mathbb C}\int_0^t f g'\,dt .
$$
第一差分为 $(f-f(0))d_{\mathbb C}g$ 与 $f(0)d_{\mathbb C}(g-g(0))$，两项都合要求。反向若 $f\in tR$，则 $h=\int_0^t f g'\,dt\in t^2R$，而
$d_{\mathbb C} h=\mathcal I(dt\wedge dh')$。故右端也包含于左端。

## 二　每个实际来源有一个秩限制

对任意 $a\ge1$，在 217 式 (3) 中沿 $W_{p,a}$ 的任一 $k$ 线性泛函取值。记所得 $\xi(t)=\mathcal I(\gamma^*\eta)$，其中 $\eta$ 是光滑参数簇 $S/k$ 上的闭 $(a+1)$ 形式。记 $h=\dim S$。由闭性，
$$
       d_{\mathbb C}\xi(t)=
             (\gamma^*\eta)_{dt=0}-(\gamma(0)^*\eta) .              \tag{2}
$$
右边第二项是常数幂级数，第一项只删掉显含 $dt$ 的项。这由比较 $dt$ 系数后积分直接得到。

选择任意有限组 $\mathbb C/k$ 导子作行，再选择任意有限组有序的 $a$ 元导子组作列。将 $d_{\mathbb C}\xi$ 执行在各行与各列上，得矩阵 $M(t)$。在中心附近取 $S$ 的 $h$ 个 étale 坐标。第一项是这些坐标拉回后逐系数微分的 $a+1$ 次外积的线性组合，故在第一个槽上通过 $R^h$ 分解。第二项同理。因此
$$
                 M(t)\ \text{通过}\ R^{2h}\ \text{分解}.                \tag{3}
$$
此结论保留在每个 $R_N=\mathbb C[t]/(t^{N+1})$ 上，不要求实际类是单位的外积。若只知 $\xi\in\mathcal T_a$，直接用有限个生成式的全部 $f_{\nu i}$ 作参数，也给出某个固定的 $h$。

取系数域中可数多组彼此代数独立的 $c_{j,0},\ldots,c_{j,a}$，$j\ge1$，考虑
$$
              \xi=\sum_{j\ge1} t^j c_{j,0}\,
                         dc_{j,1}\wedge\cdots\wedge dc_{j,a}.          \tag{4}
$$
每项只用一次外积。沿前 $N$ 组微分的对偶导子取行，列为各组删一枚后其余 $a$ 枚的有序组，调整每列一次符号。导子存在，因为可将所选超越独立元补成超越基。所得矩阵模 $t^{N+1}$ 正好是
$$
                     \bigoplus_{j=1}^N t^j I_{a+1}.
$$
它的像作为 $R_N$ 模至少需要 $(a+1)N$ 枚生成元，直接模其自身的 $t$ 倍可见。另一方面 (3) 中间自由模的任一子模至多需要 $2h$ 枚生成元。可取回到 $R^{2h}$ 用主理想整环上的自由子模定理，再投回。因此
$$
                              2h\ge(a+1)N .                            \tag{5}
$$

特别 (4) 不在 $\mathcal T_a$ 中。只要 $B_{p,a}\ne0$，将它张任一非零 $k$ 基向量，取能在该基向量上读一的泛函用 (5)，就得到一份相容整群中的类，任意有限阶都能直接由实际盘实现，整塔却无共同实际类。因而实际像闭合，当且仅当全部 $a\ge1$ 对应的几何空间为零。

## 三　完全显式的原簇与线性量级的参数代价

任取 $a\ge1$，固定一条 $k$ 上的椭圆曲线 $E$ 及其原点，取 $X_0=E^a$。选 $H^1(E,\mathcal O_E)$ 非零基 $\epsilon$。在 $E\times E$ 上取 Poincaré 线丛
$$
            \mathcal P=\mathcal O(\Delta_E-\{o\}\times E-E\times\{o\}).
$$
对第一因子，$\mathcal P-1$ 的余维一类在 $H^1(\mathcal O_E)\otimes H^0(\Omega_E^1)$ 位置为 $\epsilon\otimes\omega$，$\omega\ne0$，因对角线给完美配对的逆。只需按约定整体选一次号。沿第二位置取任一 $Q\in E(\mathbb C)$，在 $E_\mathbb C/k$ 的绝对 $HH_0$ 中 $\mathcal P_Q-1$ 的陈特征就只剩 $Q^*\omega$ 与 $\epsilon$ 的乘积。秩及普通次数为零，含第二因子正次上同调的项在点上消失，第一因子的更高上同调为零。

取 $\lambda_j\in\mathbb C^\times,\ Q_{j,i}\in E(\mathbb C)$，使全部 $\lambda_j$ 及各 $Q_{j,i}$ 的某一非恒定有理坐标彼此代数独立。可逐次指定独立坐标再取有限映射的原像。于是 $d\lambda_j$ 及 $\omega_{j,i}=Q_{j,i}^*\omega$ 在全部位置独立，并且都是闭的一形式。取
$$
        x_j=\boxtimes_{i=1}^a(\mathcal P_{Q_{j,i}}-1)\in K_0(X).
$$

在实际盘上给出整类
$$
                  z_N=\sum_{j=1}^N [\exp(t^j\lambda_j)]\cdot x_j .
$$
它在 $p=a$ 且有 $a$ 枚底微分的位置，读数恰为
$$
       \left(\sum_{j=1}^N t^j\lambda_j\,
                     \omega_{j,1}\wedge\cdots\wedge\omega_{j,a}\right)
                                  \otimes\epsilon^{\boxtimes a},
$$
至多差统一取号，其余位置全为零。按 1409，各层截断用 $z_N$ 取得一份相容整类。也可从单位本身看出 $z_{N+1}-z_N$ 在 $R_N$ 上已经为零。对 $d\lambda_j,\omega_{j,i}$ 的对偶导子执行第二节的证明，仍得 (5)，故不存在一份贯穿整塔的实际 $K_1$ 类。

以一份 $k$ 上光滑有限型参数簇 $S$、$K_1(X_0\times S)$ 上的类和一条 $\mathbb C[[t]]$ 弧作为实现，允许选择随 $N$ 改变。实现此例前 $N$ 阶所需的最小 $\dim S$ 满足
$$
              \left\lceil\frac{(a+1)N}{2}\right\rceil
                           \le \dim S_{\min}\le (a+1)N .
$$
下界只读所指定的一个位置。上界取 $(\mathbb G_m\times E^a)^N$ 上的普遍单位与 Poincaré 外积，代入所给的指数幂级数和点，必要时缩到包含中心的仿射开部。即使允许各次重选整类，实际参数维数仍须至少线性增长。

例子在椭圆曲线本身就成立。这里的失败发生在保留正次数底域微分时，并非某枚贝蒂有理霍奇类不能代数实现。无底微分位置仍由主册 1410 的普通代数类控制。
