# 球面上的霍奇类（十六）每个允许的整倍率都能在同一张余切丰沛簇上发生

**工作手证，待复核。** 保持 [XV](./sphere-XV.zh.md) 的两枚非负生成元。对 $\Delta>0$ 的球面，
$$
                     \kappa\mid\Delta,\qquad
                   \Delta/\kappa\mid F,\qquad F=(p-1)! .
$$
下文 $p\ge2$，$N=2p$。对同一个 $p$，存在同一张光滑单连通复射影 $N$ 维簇 $S$ 及一张光滑很丰沛除子的仿射补集 $U$，使得

* $\Omega_S^1$ 丰沛，$K_S$ 很丰沛。$S$ 自身的普通有理霍奇猜想在所有余维成立。
* 对每个正因子 $d\mid F$，有一枚嵌入 $\mathbb S^N\hookrightarrow U$ 的真实非零霍奇球面，拉回的环境复切丛平凡，且
$$
                               \boxed{\Delta/\kappa=d.}                 \tag{1}
$$
各方向均可在同一张 $S$ 上用真实的代数向量丛和代数循环检测。这里不要求不同球面的像互不相交。

## 一　两种整读数的差

取标准光滑射影二次曲面 $Q^N$，即 IX 的射影闭包。实球面的同调泛函记为 $u$，其在一个极大线性空间类上为一，且杀掉全部正次乘积。因此对任一拓扑 $K$ 类 $E$，$u(\operatorname{ch}_p E)$ 为整数，由球面 Bott 整性即得。

另取
$$
                      G=\operatorname{Gr}(p,2p)
$$
及其秩 $p$ 万有子丛 $\mathcal T$。$H^N(G,\mathbb Z)$ 中，全部权为 $p$ 的 $c_j(\mathcal T)$ 单项式是一组整基。这只用标准 Schubert 胞腔与 $H^*(BU(p),\mathbb Z)=\mathbb Z[c_1,\ldots,c_p]$。事实上从 $G$ 到无限 Grassmann 簇，第一次多出胞腔要有一个分拆超过 $p\times p$ 方框，实维至少 $2p+2$。因此可定义整泛函 $v$ 在 $c_p(\mathcal T)$ 上为一，在其它该权的单项式上为零。它消去所有正次乘积。对任一拓扑 $K$ 类 $E$，
$$
           v(\operatorname{ch}_p E)\in\tfrac1F\mathbb Z,\qquad
           v(\operatorname{ch}_p\mathcal T)=(-1)^{p-1}/F .
$$
同样由 Newton 关系即得，$v$ 在这里不必来自整球面。

取
$$
                Y=Q\times G\times G\times\mathbf P^1 .
$$
以限定其它位置为固定点把三份泛函记为 $u,v_1,v_2$，对每个 $d\mid F$ 令
$$
                       \lambda_d=u+\frac Fd(v_1-v_2).
$$
它们在 $H^N(Y,\mathbb Z)$ 上均有整值且均取到一，全部消去正次乘积，也消去 $c_p(TY)$。最后一条因为 $c_p(TQ)$ 是超平面幂的倍数，且两份 $G$ 的切丛贡献相同。全体整拓扑 $K$ 类的 $\operatorname{ch}_p$ 在 $\lambda_d$ 下恰取遍 $\frac1d\mathbb Z$，其中 $(-1)^{p-1}/d$ 已由第一份 $\mathcal T$ 取得。

## 二　切片后不增整分母

在 $Y$ 上取很丰沛外积极化 $h$，最后一份取 $\mathcal O(1)$。令 $j:S\hookrightarrow Y$ 为同一次数足够高的很一般完全交，维数 $N$，余维 $c=\dim Y-N\ge N$。按 VII 所用丰沛余切定理及弱 Lefschetz，得所说的单连通和丰沛性。

低于 $N$ 次的上同调均由 $Y$ 同构给出。并且
$$
          \operatorname{Hdg}^p(S)=j^*H^N(Y,\mathbb Q).                 \tag{2}
$$
可直接用平行 [jets 291 式 (2)](../JetCriteria/291-moving-coniveau.zh.md) 的单点辅助情形，有限态射取嵌入。其典范插值只要求在一枚一般点上满射，由大扭即可。于是 $S$ 全部余维的有理霍奇类代数，高于中次者先用硬 Lefschetz。$H^N(Y,\mathbb Z)$ 在 $H^N(S,\mathbb Z)$ 中的像饱和，因整同调 $H_N(S)\to H_N(Y)$ 满，且两边 $H_{N-1}=0$。所以 (2) 也识别全部整霍奇类。在 $Y$ 上各整上同调均由胞腔的闭包类生成。

此时对任意 $\xi\in K_0(S)$，存在一枚 $\widetilde\xi\in K^0_{\rm top}(Y)$ 使
$$
       \operatorname{ch}_i(\xi)=j^*\operatorname{ch}_i(\widetilde\xi)
                                     \qquad(0\le i\le p).             \tag{3}
$$
注意右端要求**整**拓扑 $K$ 类。两张簇的整上同调均无挠且集中在偶次。$S$ 的这一点由低次同构、中次的泛系数定理及以上的 Poincaré 对偶得到。
故复 $K$ 理论的 [Atiyah–Hirzebruch 谱序列](https://math.gmu.edu/~yloizide/Atiyah-Hirzebruch.pdf) 在第二页退化。每个骨架分次 $2i$ 是 $H^{2i}(-,\mathbb Z)$，在这个分次上首个陈特征正是到 $H^{2i}(-,\mathbb Q)$ 的通常包含。后一归一化可在各 $2i$ 维胞腔的相对群上检验，因球面 Bott 元的首个陈特征积分为一。故扣掉较低次陈特征后，下一枚陈特征自动整，反向任一整类也都能取为某枚整拓扑 $K$ 类的首项。

从秩开始逐级在 $Y$ 上取提升并在 $S$ 上扣掉对应的限制。每一步剩下的首项仍为霍奇类，因为 $\xi$ 本来代数，而 $Y$ 的全部同调都为对角型。低于中次用整弱 Lefschetz，中次用 (2) 的饱和性。有限步相加即得 (3)。

## 三　同一张仿射开部里的实际球面

各 $\lambda_d$ 经硬 Lefschetz 由某个 $b_d\in H^N(Y,\mathbb Q)$ 给出
$$
              \lambda_d(\delta)=\int_Y b_d\,[S]\,\delta .
$$
因此 $\beta_d=j^*b_d$ 为 $S$ 上非零有理霍奇类，消去全部正次乘积及 $c_p(TS)$，分别用弱 Lefschetz 和法丛正合列如 VII。$h|_S$ 的整本原性仍由最后的射影直线因子保证。

按 III，可在同一张仿射补集内实现某个正整数 $m_d$ 倍的 $\beta_d$ 为嵌入球面的同调对偶，且其上环境复切丛平凡。由 (2) 的整格版本，每枚整代数类对它的取值均为 $m_d$ 的倍数，在第一份 $Q$ 的极大线性空间类上恰取 $m_d$。所以 $\Delta=m_d$。由 (3) 及第一节，每枚整代数 $K$ 类的球面指数均为 $m_d/d$ 的整倍，第一份万有子丛实际达到 $\pm m_d/d$。球面 Bott 整性也给出 $d\mid m_d$。因此 $\kappa=m_d/d$，证 (1)。

这里真正起作用的是同一张簇上的两类**整数**读数，而非通常有理霍奇猜想的真假。改用有理系数，非零检出的条件完全相同。若希望比较所需的具体整数次数，二者的差别已经由这些实际几何对象取满。
