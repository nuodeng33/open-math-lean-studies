# 在保留标记的完全交上算清霍奇商，新增的每个方向都有实际分量

沿 [106–108](./sum-sheet-joint.md)。记 $Y=Q\times S$，$j=2p$，$H=c_1(\mathcal O_Q(1))$，$x=c_1(A)$，$D=NH+kx$。在预先给定的平面内取有限多张两两不交的光滑连通图 $G_a\subset L\times S$，每份均向 $L$ 和向 $S$ 有限，如 [107](./sum-plane-integral.md)。记 $G$ 为它们的并。令 $M$ 为过 $G$ 的 $j$ 份 $D$ 型截面的完全交，记 $i:M\hookrightarrow Y$。以下系数有理，$\mathcal A^b$ 为有理代数循环的类张成，记
$$
                  T^b(Z)=\mathrm{Hdg}^b(Z)/\mathcal A^b(Z).
$$

**手证定理。** 固定充分大的 $k$，再取任意充分大的 $N$，对上述截面系的很一般 $M$，有两条直和等式
$$
\begin{aligned}
 \mathrm{Hdg}^p(M)&=i^*\mathrm{Hdg}^p(Y)
                                 \oplus\bigoplus_a\mathbb Q[G_a],\\
 \mathcal A^p(M)&=i^*\mathcal A^p(Y)
                                 \oplus\bigoplus_a\mathbb Q[G_a].
\end{aligned}                                                       \tag{1}
$$
因而
$$
                     \boxed{\quad T^p(M)\simeq\bigoplus_{b=1}^p T^b(S).\quad}
                                                                       \tag{2}
$$
这里通过 $i^*$ 和外积实现，且 (1) 的右端是直和，不存在未扣清的一份共有方向。可以同时处在 [108](./sum-sheet-joint.md) 的实球面通常开部内。

## 一　过图线性系在吹起后读回全部霍奇类

置 $\pi:\widetilde Y=\operatorname{Bl}_G Y\to Y$，例外除子为 $E$。与 106 第二节同样，$\widetilde D=\pi^*D-E$ 对 $N,k$ 充分大很丰沛，且截面群正是 $H^0(Y,I_G(D))$。$\widetilde Y$ 中相应完全交 $\widetilde M$ 正是 $\rho:\operatorname{Bl}_G M\to M$。在 $G$ 处，$M$ 的方程沿 $G$ 法方向处处微分独立，可把它们补为 $G$ 的局部坐标。扣去例外因子后的方程在每张吹起坐标图中就给该严格变换。令 $\widetilde i:\widetilde M\hookrightarrow\widetilde Y$。

由平行 motivic 分支 [jets 289](../JetCriteria/289-two-incidence.zh.md)–[291](../JetCriteria/291-moving-coniveau.zh.md) 应用于嵌入，有
$$
          \mathrm{Hdg}^p(\widetilde M)
                         =\widetilde i^*\mathrm{Hdg}^p(\widetilde Y).       \tag{3}
$$
这里需核验用线性系的方式。取固定很丰沛
$$
                    D_0=\pi^*(N_0 H+k_0 x)-E .
$$
不能把 $\widetilde D$ 直接说成 $D_0$ 的高次幂，因 $E$ 的系数始终是一。以下说明所需的两点关联与环面构造在此处直接成立。

在 $\widetilde Y$ 上完整系 $|\widetilde D|$ 分离任意两点。由 289 的证明，不变自同态只须在变动空间上由对角生成，因而变动空间若非零即在单值下不可约。此处不需任何次数之和假设。

为看见非零全纯 $j$ 形式，取 $y\in\widetilde Y\setminus E$。在 $Y$ 上选 $2j$ 枚 $H+x$ 的截面，局部标架下在 $y$ 给一套参数 $u_1,\ldots,u_{2j}$。每两枚相乘再乘一份 $\widetilde D-2\pi^*(H+x)$ 在 $y$ 不灭的截面，得 $j$ 枚 $\widetilde D$ 的退化方程。分别减去 $s$ 乘一般截面。如 290，每份局部方程只需用可逆函数改换其中一枚坐标，即成为 $\widetilde u_{2l-1}\widetilde u_{2l}=s$，所有坐标仍同时独立。在 $s=1$ 可入任一给定参数开部，故小正 $s$ 时平滑。

伴随输入在 $y$ 可不灭，因
$$
 K_{\widetilde Y}+j\widetilde D
       =\pi^*(K_Y+jD)+(3p-1-j)E
       =\pi^*(K_Y+jD)+(p-1)E .
$$
第一项充分正时全局生成，第二项的典范截面在此点不灭。由该截面给出的全纯 $j$ 形式沿局部实环面的积分趋于非零常数，全部环境类沿该环面为零。于是变动部分有非零 $(j,0)$ 型。

由 [291](../JetCriteria/291-moving-coniveau.zh.md) 第一节的 Hodge 轨迹论证，很一般纤维上的变动部分中全部有理霍奇类的张成在单值下不变。因不可约和上述极端型，它只能为零，得 (3)。该应用只需固定 $N,k$ 的参数空间完整系。

同样有
$$
            \mathcal A^p(\widetilde M)
                          =\widetilde i^*\mathcal A^p(\widetilde Y).      \tag{4}
$$
事实上按平行 review [sphere-VII 第一节](../JetCriteria/sphere-VII.zh.md)，任一这样的代数类推到 $\widetilde Y$ 后等于 $\widetilde D^j$ 乘某枚代数类。按 (3) 原类本来来自一枚霍奇类，故硬 Lefschetz 的单射保证这枚霍奇类恰为所求代数类。这里不需假设环境上的逆算子代数。

将 (3)、(4) 沿 $\rho$ 推前。拉回自 $Y$ 的部分恰给 $i^*$ 项。$\widetilde Y$ 上其余吹起分量在例外除子外限制为零，故在 $\widetilde M$ 限制后再推到 $M$，像在 $G$ 以外为零。由余维恰为 $p$ 的带支撑对偶，这些像只能在各 $[G_a]$ 张成内。每枚 $[G_a]$ 本身已是实际循环，且 $\rho_*\rho^*=1$。因此 (1) 两行均已证为和，尚须核对为直和。

## 二　各图彼此独立，扣掉环境投影后仍然独立

在 $H^j(Y)$ 上取一份沿 $Q$ 端次数分组的固定 Künneth 基。第 $l$ 组的 $Q$ 端次数为 $2l$，$0\le l\le p$。环境限制的交阵 $B_N$ 来自对 $D^j$ 的积分，故
$$
            B_N=N^j S_N B_1 S_N,\qquad S_N|_l=N^{-l} .
$$
两位置 $l,l'$ 的配对恰使用 $j-l-l'$ 枚 $H$，即得上式。$B_1$ 可逆，因 $H+kx$ 丰沛，所以 $B_N^{-1}$ 在固定基中每项均为 $O(1)$，由 $l+l'\le 2p=j$。

每张图与环境各基类的交数不随 $N$ 改变，故图的环境正交投影彼此之间的交数全是 $O(1)$。另一方面 $G_a$ 彼此不交，每份自交由法丛给出
$$
 \begin{aligned}
     \int_M [G_a]^2
       &=\int_{G_a}\left[c(N_{G_a/Y})(1+D)^{-j}\right]_p\\
       &=(-1)^p\binom{j+p-1}p N^p\,\deg(G_a\to L)+O(N^{p-1}).
 \end{aligned}
$$
因此扣去环境正交投影以后，乘 $(-1)^p$ 的交阵仍在 $N$ 充分大时正定。得 (1) 的独立性。

## 三　整个缺口不随所选的图数和标记改变

由 (1) 取商即得 $T^p(M)\simeq T^p(Q\times S)$。$Q$ 的各次都是 Tate，且各位置和其对偶都有实际循环。故按 Künneth 即得 (2)，因为 $H^{2l}(Q)$ 在 $l<p$ 时一维，$l=p$ 时配的 $S$ 端零次全已代数。对 $p$ 以下若已知有理霍奇猜想，则 $T^p(M)$ 与 $T^p(S)$ 本身相同。此时这个同构可取为 $t^*$，逆为 $e^{-1}t_*$。

全部很一般条件只删去可数批真代数闭集，所以仍可保证 [108](./sum-sheet-joint.md) 的实分支开条件。对于这一批 $M$，不论多少图已经通过过图构造成为全局实现，不能仅靠这些新出现的霍奇方向填充原来的缺口。需要找出能在 $S$ 上本来就配对非零的循环，或脱离这里的很一般过图条件。
