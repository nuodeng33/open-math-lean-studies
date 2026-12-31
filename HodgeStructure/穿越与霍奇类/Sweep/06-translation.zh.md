# 任意光滑射影簇的一参数换底及其全部霍奇方向

本页把[扫掠下降](./01-sweep.zh.md)用在一个确定的几何作法上。平移只需一个参数，底曲线和覆盖均可预先固定。以下为手证，未宣称已完成几何形式化。

## 1　正反两个方向

令 $X$ 为任意光滑连通复射影簇，维数 $m=2n\ge4$。取足够高次很丰沛束 $L$ 的一组 Lefschetz 铅笔 $[A:B]$，光滑基底 $W=(A=B=0)$，选无穷成员 $D_\infty=(B=0)$ 光滑。记
$$
        \pi:\widehat X={\rm Bl}_W X\to\mathbb P^1,\quad
        s:\widehat X\to X .
$$
预定任意光滑连通射影曲线 $C$ 和任意非恒定态射 $h:C\to\mathbb P^1$。只让 $t$ 在仿射直线上变化。取
$$
  h_t=h+t,\qquad
  Y_t=\widehat X\times_{\pi,\mathbb P^1,h_t} C,
  \qquad q:Y_t\to\widehat X,\qquad i:Y_t\hookrightarrow X\times C .
$$
$Y_t$ 是 $X\times C$ 中线丛 $L\boxtimes h^*\mathcal O(1)$ 的丰沛除子，仿射方程为 $A=(h+t)B$。避开有限多个参数可使 $h_t$ 在铅笔的所有坏值上无分歧，因此 $Y_t$ 光滑，亦连通。记 $\mathcal H^{2p}$ 为有理 $(p,p)$ 类。

**工作定理。** 对很一般 $t$，所有 $2p\le m$ 同时有直和
$$
 \mathcal H^{2p}(Y_t)
    = q^*\mathcal H^{2p}(\widehat X)\ \oplus\
      i^*\mathcal H^{2p}\bigl(H^{2p-1}(X)\otimes H^1(C)\bigr).        \tag{1}
$$
第二项指乘积上相应 Künneth 直和项内的霍奇类，$p=0$ 时记零。高于中次的霍奇类由这些方向乘丰沛类生成。记 $\mathrm{HC}$ 为全余维有理霍奇猜想，则同一很一般参数上
$$
 \mathrm{HC}(Y_t)\quad\Longleftrightarrow\quad
                 \mathrm{HC}(X\times C)\ \text{且}\ \mathrm{HC}(W). \tag{2}
$$
若铅笔也取很一般，右端只需 $\mathrm{HC}(X\times C)$。因此有不依赖数值估计的实例。例如在 $X=\mathbb P^m$ 上取很一般的两个足够高次齐次式 $A,B$，则对**任何预定**的 $C,h$，很一般 $t$ 的 $Y_t$ 满足全余维有理霍奇猜想。允许 $h$ 有任意分歧重数。没有给所有 $C,h$ 选择同一个 $t$ 的全称结论。

## 2　为什么平移没有增加高阶方向

记 $U=\mathbb P^1\setminus S$，$S$ 为铅笔的有限坏值集，$U_t=h_t^{-1}(U)$。在 $U$ 上取消失变分
$$
               V=(R^{m-1}\pi_*\mathbb Q)_{\rm van}.
$$
由[第 4 份](./04-ambient.zh.md)中的伴随序列计算，$V$ 的 Hodge 首指标跨度为 $m-1>1$。限制到铅笔的单值在复数上不可约。可以选一般线使用基本群满射，再沿全部 Lefschetz 铅笔开部平移，也可以直接用消失圈轨道。任一有限覆盖上仍不可约，因为单值由有限个 Picard–Lefschetz 幺幂变换生成，任一有限指数子群含各生成元的某个正幂，而这种变换满足 $(T-1)^2=0$，故不变子空间也被原生成元保持。

覆盖 $h_t$ 的固定中间覆盖只能在无穷远分歧。事实上有限分歧值都随 $t$ 平移。连通曲线覆盖若只在无穷远允许分歧，限制到 $\mathbb A^1$ 即为连通有限 étale 覆盖，次数一。这一步也适用于参数有限换底后才出现的商。因此[第一次计算的 (3)](./01-sweep.zh.md)给
$$
   \mathcal H^m H^1(U_t,h_t^*V)
                =h_t^*\mathcal H^m H^1(U,V).                       \tag{3}
$$
注意 $H^1(U,V)$ 是**原铅笔**的整个一次上同调，这里未删去固定基底 $W$ 的贡献。

取 $\gamma\in\mathcal H^{2p}(Y_t)$，$0<2p\le m$。扣除 $(\deg h)^{-1}q^*q_*\gamma$ 后，不妨设 $q_*\gamma=0$。光滑开部 $Y_t^\circ=Y_t|_{U_t}$ 的 Leray 只有底次数零、一两列。$R^{2p}\pi_*$ 是常值。对 $2p\le m-2$ 用弱 Lefschetz，对 $2p=m$ 用其对偶和硬 Lefschetz。故零次列的读数必为零。在 $U$ 再删去 $h_t$ 的有限分歧值后，$q_*$ 即各页迹，常值截面被乘以 $\deg h$。删点的限制在 $H^0,H^1$ 上都是单射，因此这一检验足够。

于是 $\gamma|_{Y_t^\circ}$ 来自一次列中的霍奇类。$R^{2p-1}\pi_*$ 是常值 $H^{2p-1}(X)$，只有在 $2p=m$ 时另有 $V$ 直和项。后一项由 (3) 来自底，在迹为零时也必须消失。前一项的最低权为 $H^{2p-1}(X)\otimes H^1(C)$，由 $i^*$ 实现。$q_*$ 杀掉这一混合项，因曲线迹 $H^1(C)\to H^1(\mathbb P^1)$ 为零。此处也可在光滑射影簇之间使用 $\pi$ 与 $h_t$ 的横截换底，得 $q_*\pi_C^*=\pi^* h_{t*}$，再用投影公式，其中 $\pi_C:Y_t\to C$。

## 3　坏纤维也不增加这些方向

扣去上述混合类后，余项仍迹零且支撑在坏纤维上。坏纤维为 $D_s$，铅笔基底在每个成员内是 Cartier，吹起不改变该成员，$h_t$ 在坏值上无分歧。定位序列与对偶表明支撑像来自各
$$
                    H_{2m-2p}(D_s,\mathbb Q).
$$
这些同调群由 $a|_{D_s}\cap[D_s]$ 张成，$a\in H^{2p-2}(X)$。确实，光滑成员时由弱 Lefschetz 和对偶得其维数为 $b_{2p-2}(X)$。奇异成员附加一个消失圈的锥，不改变次数 $\ge m$ 的上同调，因为消失圈非零，见 [Schnell 引理 4](https://arxiv.org/pdf/0711.3927#page=9)。另一方面上述同调类与 $b|_{D_s}$ 的配对为 $\int_X ab\,c_1(L)$，其中 $b\in H^{2m-2p}(X)$。由硬 Lefschetz，$a\mapsto c_1(L)a$ 在此次数单射，故这些类的秩已满。

推到 $Y_t$ 得 $q^*s^*a$ 乘一个纤维的上同调类。各点纤维在上同调中相同，且均为 $\widehat X$ 上纤维类拉回的 $1/\deg h$ 倍。故整个余项是 $q^*$ 的像，而它的迹为零，必为零。$i^*$ 在 $2p\le m$ 单射，因为 $Y_t$ 在 $X\times C$ 中丰沛。由不同的迹读数得 (1) 为直和。

## 4　从换底簇反向恢复积簇

若 $\mathrm{HC}(X\times C)$ 和 $\mathrm{HC}(W)$ 成立，则 $\mathrm{HC}(X)$ 成立，吹起公式给 $\mathrm{HC}(\widehat X)$。由 (1) 和硬 Lefschetz 得 $\mathrm{HC}(Y_t)$。对高次方向只需先取霍奇原像再乘丰沛类，未假定逆 Lefschetz 是代数对应。

反之，有限满射 $q$ 的拉回再推前和吹起公式立即恢复 $\mathrm{HC}(\widehat X)$、$\mathrm{HC}(X)$ 及 $\mathrm{HC}(W)$。剩下的是 $X\times C$ 的混合项。以下对 $p$ 归纳，$2p\le m$。取
$$
 \eta\in\mathcal H^{2p}
            \bigl(H^{2p-1}(X)\otimes H^1(C)\bigr).
$$
很一般 $t$ 上若 $i^*\eta$ 已代数，便能在平移族总空间的稠密参数开部取有理代数循环，使其每个纤维的类等于 $i^*\eta$。说明如下。相对 Hilbert 概形的有限乘积和有理线性组合仅有可数种选择，剔除所有不支配参数底的分量的像。在支配分量上，普遍平坦循环的上同调类在纤维上局部恒定，与从环境拉回的读数相等这一性质沿连通分量保持。取一般有限多截面并推前除以度数即可。这里只在很一般原点上使用代数性，未把任意特殊点的循环强行摊开。可比较 [Kerr–Pearlstein 对铅笔摊开法的叙述](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/topstrat.pdf#page=332)。

令 $Z=X\times C$。在 $B(x)\ne0,\ h(c)\ne\infty$ 时，参数 $t=A(x)/B(x)-h(c)$ 唯一。因此总空间这个开部就是 $Z$ 的开部。把刚才的循环在 $Z$ 中取闭包为 $\sigma\in{\rm CH}^p(Z)_{\mathbb Q}$。在一个一般光滑参数上，$i^*(\eta-[\sigma])$ 支撑于
$$
         W\times C\quad\text{与}\quad
         D_\infty\times h^{-1}(\infty)
$$
的并。这里在所选参数外删去的其它参数不影响该纤维的共同开部。

这些支撑分量都是 $Y_t$ 上光滑除子，交集也光滑。取带支撑的精确序列与纯权部分，差来自各光滑分量的 $2p-2$ 次霍奇类的 Gysin 像，混合项不需在交集另加原像。具体可对闭并用同调 Mayer–Vietoris，交集的下一低次同调权不同，最低权像已来自各分量，再用纯霍奇结构半单性选霍奇原像。

对等式两边作用上同调投影
$$
                      \Pi=1-\frac{q^*q_*}{\deg h}.
$$
它在 $i^*$ 的像上恰好选取 $H^1(C)$ 混合项。来自 $X$ 的项以及乘曲线点类的项都在 $q^*$ 像内。混合项则已在第 2 节证明迹零。$[\sigma]$ 的混合项本身代数，因为曲线上的一次投影由 $\Delta_C-\{c\}\times C-C\times\{c\}$ 实现。

这个投影同时消掉所有边界的非混合项。对 $D_\infty$ 上的 $2p-2\le m-2$ 次类，弱 Lefschetz 使它来自 $X$，推前只多乘一份点纤维类。对 $W\times C$，$u\otimes1$ 的 Gysin 像是 $\widehat X$ 上例外除子 $W\times\mathbb P^1$ 中 $u\otimes1$ 推前的 $q^*$ 拉回。这是有限平坦换底，亦可用例外因子横截性。乘曲线点类仍是 $q^*$ 像。此处包括 $H^{m-2}(W)$ 中不来自 $X$ 的部分，无须把它强行提升到 $X$。

余下的边界混合项来自
$$
       H^{2p-3}(W)\otimes H^1(C)
            \simeq H^{2p-3}(X)\otimes H^1(C),
$$
因为 $2p-3<m-2=\dim W$。右边的霍奇原像 $\delta$ 由归纳假设代数化，$p=1$ 时这一项为零。$W\times C$ 作为 $Y_t$ 的除子是例外因子拉回，其类等于
$$
       i^*(\operatorname{pr}_X^*c_1(L)
                       -\operatorname{pr}_C^*h_t^* c_1(\mathcal O(1))).
$$
由投影公式，其 Gysin 像是 $i^*$ 作用于 $\operatorname{pr}_X^*c_1(L)\delta$，曲线二次项与 $H^1(C)$ 相乘为零。因此经 $\Pi$ 选出混合项之后，$i^*\eta$ 等于 $Z$ 上某个代数类的限制。弱 Lefschetz 给限制单射，所以 $\eta$ 自身代数。这完成归纳。因 $\dim Z=m+1$ 为奇数，高次再用硬 Lefschetz，即得 (2)。

## 5　很一般铅笔与一个具体族

当铅笔也取很一般时，$\mathrm{HC}(X)$ 已推出 $\mathrm{HC}(W)$。低于中次用弱 Lefschetz，高于中次再用硬 Lefschetz。在 $D_\infty$ 上变动另一个高次超平面得到 $W$。其消失部分在复数上不可约，且由伴随序列具有非零 $(m-2,0)$ 分量。这里取足够高的原极化幂，$h^0(K_X+2L)-2h^0(K_X+L)$ 的最高项系数为正。故很一般消失部分无有理中央霍奇方向，否则其平移张成的非零不变子空间处处为中央型，与不可约性和端点型别矛盾。固定部分来自 $D_\infty$，又来自 $X$。可以在全体光滑铅笔参数底使用同一结论，因为其单值包含固定 $D_\infty$ 后的单值。

例如 $X=\mathbb P^m$，$h=[P:Q]$，则
$$
             A(x)Q(c)-B(x)\bigl(P(c)+tQ(c)\bigr)=0
$$
给出只使用两对分离变量的光滑射影例子。取 $C=\mathbb P^1,\ h(c)=c^k$ 也可以。尽管映射有两个高阶分歧点，固定商论证不变。这类方程参数高度相关，不能直接把全部双齐次式的很一般定理代入。取别的 $X$ 且 $C=\mathbb P^1$ 时，(2) 在很一般铅笔上直接成为 $\mathrm{HC}(Y_t)\Longleftrightarrow\mathrm{HC}(X)$。这也明确显示了原题的难处仍然保留。
