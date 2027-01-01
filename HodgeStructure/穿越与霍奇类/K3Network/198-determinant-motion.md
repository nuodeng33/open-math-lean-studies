# 用两批真实运动的微分比较检测带号交数

沿 [178](./178-elliptic-node.md) 和 [179](./179-ruling-test.md)，记 $Z=\widetilde Y$，$\dim Z=2r+1$，$r=86$，$W=\sum_{y,\delta}\delta [L_y^\delta]$。这里 $\delta=\pm1$，所用平面可以在各自族内任意更换。下面只使用这一个已知整循环及通常的行列式线丛，给出 [197](./197-opposite-planes.md) 中参数加权的无条件实现及一个**还未通过**的比较检验。

## 一　用所有光滑射影曲线检验行列式

对任意复射影参数概形 $R$ 和 $Z\times R$ 上的完美复形 $\mathcal Q$，令
$$
 \Lambda(\mathcal Q)=\bigotimes_{y,\delta}
       \left(\det R\pi_{R*}(\mathcal Q\otimes^{\mathrm L}
                                     \mathcal O_{L_y^\delta\times R})\right)^{\delta}.
$$
这里每一份直像都是完美复形并与任意换底相容。可直接在 $L_y^\delta\times R=\mathbf P^r_R$ 上用相对射影空间的导出直像。设 $U\subset R$ 是参数开部，所有导出限制在上面都为零。典范无零截面记为 $e$，即所有无同调复形的行列式线的恒等标架之积。

先假设 $W$ 数值为零。任取光滑连通射影曲线 $D\to R$，拉回记为 $\mathcal Q_D$。由 [179 的 Euler 公式](./179-ruling-test.md) 及 $D$ 上 Riemann–Roch，
$$
        \deg\Lambda(\mathcal Q_D)
      = b(R\pi_{Z*}\mathcal Q_D)-(1-g_D)b(\mathcal Q_d)=0.
$$
这里 $d\in D$ 是任一点，$b$ 对完美复形按加性使用。第一项是先沿 $D$ 取直像再取各平面 Euler 数，换序由投影公式。特别 $\Lambda$ 在全部有理曲线上的拉回都平凡。

更强地，$\Lambda$ 拉到约化半正规化 $\nu:R^{\rm sn}\to R$ 后，取某个正整数次幂就是一份解析秩一局部系统张量结构层。对 $R^{\rm sn}$ 取光滑射影真超解消。零级每一分支上的拉回数值平凡，由除子 Hodge 指标定理得有理第一陈类为零。按 [Deligne 的权谱序列](https://www.numdam.org/item/PMIHES_1974__44__5_0/)，原第一陈类落在 $W_1H^2$。它又是 $\mathbb Q(-1)$ 经线丛给出的混合霍奇箭头的像，故必为零。可把线丛写成两张很丰沛线丛之差说明后一箭头的自然性。整第一陈类因而为扭，清一次正整数 $N$ 后由指数序列得到 $\nu^*\Lambda^N$ 来自 $H^1(\mathcal O)$。

在适当半正规复簇上，$H^1(\mathbb C)\to H^1(\mathcal O)$ 满射。确实 [Du Bois 复形零级的零阶层](https://sites.math.washington.edu/~kovacs/2013/papers/Kovacs_Schwede_Smith__The_canonical_sheaf_of_Du_Bois_singularities.pdf#page=14) 是半正规化的结构层，故此时 $H^1(\mathcal O)$ 单射到该级一次超上同调。由 [Du Bois 谱序列退化](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/pure-subrings-of-du-bois-singularities-are-du-bois-singularities/B854A95A0BC90F568D7821DEE9D40BB1) 常数层已满到该群。于是指数像可由局部常值过渡给出。这也可对照一般支线 142 的第一、二节。本处利用 $W$ 本身代数，完全不需先给出另一类的绝对微分提升。

## 二　不同运动须共享同一份局部全纯函数

任取 $u\in U$，在其上方唯一一点 $\widetilde u$ 的小解析邻域选取上面的局部常值标架 $e_0$。记
$$
                  \ell=N^{-1}\log\big(\nu^*e^N/e_0\big)
$$
为该邻域的小分支，取差 $\ell-\ell(\widetilde u)$ 可去掉标架及对数分支的任意性。

任给 $\gamma:(\mathbf P^1,0)\to(R,u)$。它唯一提升至半正规化。以 $\Lambda$ 在射影直线上任意全局标架 $e_\gamma$ 记
$$
             H_\gamma(s)=\gamma^*e/e_\gamma .
$$
这是有理函数，在 $0$ 处正则且非零。因射影直线单连通，$e_\gamma^N$ 与局部常值标架在曲线上的比为常数。故在零点处有**全阶**恒等式
$$
      \log\left(H_\gamma(s)/H_\gamma(0)\right)
                   = \ell(\widetilde\gamma(s))-\ell(\widetilde u).           \tag{1}
$$
因此任何有限组这样的曲线，只要提升后的切向满足 $\sum_j a_j\dot{\widetilde\gamma}_j(0)=0$，就必有
$$
                  \sum_j a_j H'_{\gamma_j}(0)/H_{\gamma_j}(0)=0 .         \tag{2}
$$
若 $R$ 在 $u$ 处半正规，或所有运动由同一光滑参数族给出，可直接比较原参数空间中的切向。允许其中一些曲线全在 $U$ 内，这些曲线对应常数 $H_\gamma$。也允许将一条曲线的零点换成另一枚有理点，只用相应局部参数。若半正规化提升尚未确认，原参数空间中两条含二阶接触的曲线可能在提升后具有不同切向，不能无条件用原切向。

## 三　在本题上精确计算一条曲线

令 $T=\widehat P$ 为 197 的正规化，$j:T\to Z$ 为有限态射，$\bar P$ 为向下收缩的正规化。取 $\bar P$ 上足够高的很丰沛线丛 $M$ 及其两截面 $g,l$，记号同时用于拉到 $T$ 的线丛与截面。$g$ 避开标记点，并预设
$$
          (l/g)(p_y^+)=1,\qquad (l/g)(p_y^-)=0 ,
$$
其中 $p_y^\pm$ 是两张平面各自收缩的点。可取两截面在每个不可约分量上都线性无关，这是因为足够高扭后可以在额外的有限多个一般点任意独立给值。取 $s$ 为射影直线的仿射参数，取两项复形
$$
              \mathcal D=
            [M^{-1}\boxtimes\mathcal O(-1)
                       \xrightarrow{g-sl} \mathcal O_{T\times\mathbf P^1}] .
$$
每一纤维箭头单射，故给一份实际平坦族。取其沿 $j$ 的有限推前为 $\mathcal Q$。在 $s=0$ 附近，支撑避开全体标定例外除子。

选择每一族中一般测试平面 $L_y^\delta$。因 $r=86$ 为偶数，它与 197 的同族平面相交于一枚点，与异族平面不交。交在 $E_y$ 内横截，且 $T$ 在交点附近嵌入 $Z$，与 $E_y$ 横截。于是 $j^*\mathcal O_{L_y^\delta}$ 的导出拉回只在一次普通约化交点上有一份零次结构层。由投影公式，决定 $\Lambda$ 的相应两项现在只是 $\mathcal O(-1)\to\mathcal O$，其箭头在仿射图正是 $g(p_y^\delta)-s l(p_y^\delta)$。

取行列式为零次项乘负一次项的逆，无同调标架为箭头行列式。因此即使不假设 $W$ 数值为零，该族仍有
$$
          H(s)/H(0)=(1-s)^{|\mathscr O|},\qquad
                    H'(0)/H(0)=-|\mathscr O|=-8\cdot87! .              \tag{3}
$$
它也确实能放到一张普通射影 Quot 概形上。沿 $Z$ 取充分高扭后的相对评价，再沿射影直线高扭使其直像全局生成，给固定自由丛的商。后者的普遍商在 $Z$ 与 Quot 的积上完美，因沿参数平坦且 $Z$ 光滑。沿参数高扭对上述乘积行列式没有影响，因各平面的两项复形虚秩零，这里的零项抵消是逐平面成立。

从而只要这条曲线在该参数的半正规化上的切向，能由有限批经过同一点且全程避开所测平面的有理运动切向线性生成，即通过 (2) 和 (3) 得 $W$ 数值非零，继而得极一般二次 K3 行列式。也允许用若干对数导数和为零的有理运动作比较。现已实际构造 (3) 的整条曲线与非零读数。缺失的是对其切向或更高喷射的独立实现。同一份 $T$ 上只动 $l$ 时存在固定线性泛函 $l\mapsto-\sum_y((l/g)(p_y^+)-(l/g)(p_y^-))$，因而在这一线性系中直接相加还不能违反式 (2)。
