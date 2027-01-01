# 284　一张任意曲面的铅笔，两枚分歧点合并时实际留下哪一部分

工作手证。取任意光滑连通复射影曲面 $S$，固定其充分高次的一般 Lefschetz 铅笔，轴共 $h$ 个点。写 $X\to S$ 为这 $h$ 个点的吹起，$f:X\to\mathbb P^1$ 为相应态射。固定光滑值 $\tau$，$F=X_\tau$，$i:F\to X$。一份例外曲线 $E$ 为截面。记
$$
 \begin{aligned}
   K&=\langle[F],[E]\rangle^\perp\subset H^2(X),\quad k=\dim K=b_2(X)-2,\\
   V&=(i^*H^1(X))^\perp\subset H^1(F),\quad \rho=\dim V=2g(F)-b_1(X).
 \end{aligned}
$$
非退化性来自 $F^2=0,\ EF=1$，以及弱与硬 Lefschetz 对 $H^1(S)$ 的应用。$i^*K=0$，$i_*V=0$。两份投影都有实际代数对应。$K$ 用曲面中次投影扣掉这两枚除子及其交型矩阵；$V$ 用曲线的一次投影及嵌入的有理 Hodge 正交投影，由曲线平方的 $(1,1)$ 定理实现后再以一次投影夹取。曲面中次投影也可直接用光滑曲线切片：从一张光滑丰沛曲线限制 $H^1(X)$，取有理霍奇左逆，由两一次因子的除子对应及曲线到 $X$ 的 Albanese/Picard 对应得到一次投影，再取转置获得三次，扣掉零和顶次即得中次。详见末段。

取双覆盖
$$
        Y_t=X\times_{\mathbb P^1}\{z^2=(u-\tau)^2-t\}.
$$
$u$ 为底仿射坐标，二次式按 $\mathcal O(2)$ 的截面解释。$t$ 在足够小的盘内。$t\ne0$ 时，覆盖曲线亏格为零，分歧避开铅笔坏值。[276、282](./282-determinant.md) 中的分解适用于个体成员，在这里给出
$$
           H^\bullet(Y_t)=H^\bullet(X)\oplus M,\qquad
                     M=H^2(Y_t)^- .
$$
上标负为换层反号，所有其它次数没有负项。$s=\dim M$ 等于铅笔节点数。一般性只在讨论族的稠密单值时才需要。由 $e(X)=2e(F)+s$ 得
$$
                           s=k+2\rho .
$$

## 一　半稳定模型与单值秩

中心是 $Y_0=X_+\cup_F X_-$，$X_\pm\simeq X$。两分量仅在 $F$ 相交。在此以外总空间光滑且相对光滑，在交处以 $(u-\tau)+z$ 和 $(u-\tau)-z$ 作坐标，方程为 $xy=t$，故总空间光滑，中心约化正规交叉。记单值为 $T$。有 $(T-1)^2=0$，因为普通附近圈层只有零、一次两层，且局部模型使两层上作用均为一，超上同调的两级过滤给出结论。于是 $N=\log T=T-1$。由全部整数幂都保交型，$N$ 反对称，$\operatorname{im}N$ 全迷向。

给 $\alpha\in K$，在两分量上分别取 $(\alpha,-\alpha)$，因限制为零，可由 Mayer–Vietoris 提到中心上同调。可以线性选取并以换层作反号平均。特殊化给 $M$ 中的 $N$ 不变向量，互相配对为原交型的两倍。这是因为特殊化保杯积，顶次迹由中心两分量各重一相加。故得一份非退化空间 $\widetilde K$，$N$ 在其正交补上平方零，因而 $\operatorname{rank}N\le\rho$。

反向按同一 Mayer–Vietoris 列，
$$
           b_2(Y_0)=\rho+2b_2(X)-1.
$$
$H^1(F)$ 的商维数为 $\rho$，两份 $H^2(X)$ 在 $H^2(F)$ 上差的秩为一。中心一枚分量的除子类限至 $Y_0$ 给两侧的 $\pm[F]$，非零且特殊化到邻近纤维为零。由[局部不变圈定理](https://www.uv.es/gajijo/motivic_aspects_degenerations.pdf#page=7)，中心特殊化满到 $\ker N$。故
$$
    \dim\ker N|_{H^2(Y_t)}\le \rho+2b_2(X)-2,\qquad
                    \operatorname{rank}N|_M\ge\rho .
$$
所以秩恰为 $\rho$。

## 二　两层双块

写
$$
  M=\widetilde K\perp H,\qquad
            H=A\oplus L,\quad L=\operatorname{im}N,\quad
                    N:A\overset{\sim}{\longrightarrow}L .
$$
$L$ 是 $H$ 的最大迷向子空间，$A$ 可取任一互补空间。这些都是有理向量空间的选择，不称为附近光滑纤维上的霍奇分解。$\ker N$ 在 $M$ 内的根基恰为 $L$，故中心适配对 $(\alpha,-\alpha)$ 的特殊化模 $L$ 与提升无关；仍是因为提升的差在两分量上都零，按顶次配对及局部不变圈定理，它对 $\ker N$ 全部为零。

取一张光滑很丰沛曲线 $j:C\to X$。为明确第一段的曲面投影，取 $j^*:H^1(X)\to H^1(C)$ 的有理霍奇左逆。经源曲线上的杯积对偶，它是一枚 $H^1(C)\otimes H^1(X)\subset H^2(C\times X)$ 中的 $(1,1)$ 类，因此由有理除子实现。它与 $j^*$ 合成，在全部次数上已经只取一次项。将这一对应转置则只取三次。再减去点及全体给出的零与顶次，即有实际中次投影。本页没有预设高维簇的 Lefschetz 逆有代数实现。
