# 将真子簇的环境提升推进到二次次数范围

以下是待独立复核的工作手证。前人 [Chen–Yang 定理 B](https://arxiv.org/pdf/2510.11865#page=1) 给出任意预先固定 $s$ 后充分大 $d$ 时，$\deg Z\le sd$ 的提升。其[定理 4.1](https://arxiv.org/pdf/2510.11865#page=14)所列充分阈值含 $(s+1)(s+3n-1)$ 项。本页试图让可取的 $s$ 随 $d$ 线性增长，不作优先权或最优性断言。证明用到第 105 页、一般超平面截点的一致位置、Bigatti–Geramita–Migliore 的提升、Ein–Voisin 的属下界及 Chiantini–Ciliberto 的焦点法。不依赖霍奇猜想。

**命题。** 设 $V_d\subset\mathbb P^N_\mathbb C$ 为很一般的 $d$ 次超曲面，$N\ge3,\ d>4N$。若 $Z\subset V_d$ 不可约，$1\le m=\dim Z\le N-2$，且 $\delta=\deg Z$ 满足
$$
                      \boxed{\quad4\delta<(d-4N)^2,\quad}           \tag{1}
$$
则 $d\mid\delta$，且存在唯一的不可约 $m+1$ 维簇 $W$，次数 $s=\delta/d$，使
$$
                     V_d\cdot[W]=[Z] .
$$
交在一般点横截，允许存在低维嵌入部分。以下先给所用的两个步骤，再证明命题。

## 1　互补线性切片上的一条曲线怎样提升

设不可约 $m$ 维 $Z\subset\mathbb P^N$ 次数为 $\delta$。若一般的余维 $m$ 线性空间 $\Lambda$ 把 $Z$ 切在一条整曲线 $C_\Lambda\subset\Lambda$ 上，$\deg C_\Lambda=s$，且
$$
                          \delta>s^2+ms,
$$
则 $Z$ 在一份次数 $s$ 的不可约 $m+1$ 维簇上。

这是 [Chiantini–Ciliberto 的焦点法](https://www.numdam.org/item/AST_1993__218__95_0.pdf#page=4)在截到点时的一种直接证明。因 $\delta>s^2$，由 Bézout 每份曲线唯一。可在 Grassmann 簇的稠密开部或其支配换底 $B$ 上取这份曲线族。具体可用次数 $s$ 的 Chow 簇标记，要求不可约、含截出的点，取支配分量并缩小。先在函数域上正规化一般曲线，再铺开和缩小，得到相对光滑射影曲线族 $\mathcal C\to B$ 及 $f:\mathcal C\to\mathbb P^N$，每条一般纤维到目标曲线双有理。必要时再作有限可分换底，为每枚一般截点在正规化上选一个原像截面。可取 $B$ 光滑，$\delta$ 枚截点彼此相异且落在 $Z_{\rm sm}$。即使有截点是曲线奇点，也可这样抬起，因为其原像为非空有限集。

令 $W$ 是这些曲线的像闭包。若 $\dim W\ge m+2$，将 $f$ 复合一般线性投影到 $\mathbb P^{m+2}$。投影中心避开一般纤维和全部已取截点，可再缩小参数。复合映射 $g$ 在一般点秩为 $m+2$，沿曲线方向导数非零。固定一条一般的光滑正规化纤维 $C$。可在其底点选 $m+1$ 枚切向量，使连同曲线切向在 $g$ 下处处一般满秩。更精确地，只需它们在纤维上一点给满秩。将这些底向量局部抬到总空间，连同曲线切向对 $dg$ 取行列式，得到非零全局截面
$$
                   K_C\otimes g^*\mathcal O_{\mathbb P^{m+2}}(m+3)|_C .
$$
不同抬起只差曲线切向，行列式不变。每枚已选择的截点处，可用对应截面的微分抬起。此时 $m+1$ 枚底向量全经 $T Z$ 的 $m$ 维空间，故行列式在这 $\delta$ 个相异点均为零。因 $\deg g^*\mathcal O(1)|_C=s$，一般平面投影给正规化属数 $g_C\le(s-1)(s-2)/2$，得到
$$
                  \delta\le 2g_C-2+(m+3)s\le s^2+ms,
$$
矛盾。又 $\dim W>m$，因为一般 $\Lambda$ 同维数至多 $m$ 的固定簇不可能交出曲线。故 $\dim W=m+1$。一般 $\Lambda$ 上 $W\cap\Lambda$ 为整曲线并含 $C_\Lambda$，由 Bertini 得相等，故 $W$ 次数为 $s$。它包含一般切片的全部截点，故包含 $Z$。

## 2　属数下界强迫一条次数小于 $\sqrt\delta$ 的曲线

先令 $Z$ 本身为曲线。取一般超平面截点 $\Gamma$，令 $a_t=\Delta h_\Gamma(t)$。这是 Artin 规约的 Hilbert 函数，满足第 105 页条件，$\sum a_t=\delta$。记 $M=\sum t a_t$。由坐标环先模线性非零因子再饱和，
$$
              p_a(Z)\le\sum_{t\ge1}(\delta-h_\Gamma(t))
                        =M-\delta+1 .
$$
的确将 $h_Z(t)-h_Z(t-1)\ge h_\Gamma(t)$ 从一累加到 Hilbert 多项式已生效处即可。另一方面用 [Chen 命题 3.1 的 Ein–Voisin 界](https://api.algebraicgeometry.nl/Article/20657/2024-5-022.pdf#page=6)，
$$
          p_a(Z)\ge p_g(Z)\ge1+\tfrac12(d-2N+1)\delta .
$$
于是 $2M\ge(d-2N+3)\delta$。由 (1)，$M>\delta^{3/2}$。

第 105 页现在给出 $\Delta h_\Gamma(k)=\Delta h_\Gamma(k+1)=s$，$1\le s\le k$，且
$$
 s<\sqrt{\delta}<\frac{d-4N}2,\qquad
                  \delta\ge s(d-2N+5-s).                           \tag{2}
$$
[Harris 一致位置原理](https://arxiv.org/pdf/math/0502145#page=9)说明一般的 $\Gamma$ 有 UPP。由 [Bigatti–Geramita–Migliore，见 Migliore 定理 6.2](https://arxiv.org/pdf/math/0502145#page=20)，$\Gamma$ 落在一条次数 $s$ 的不可约约化曲线上。若原曲线线性退化，可在其线性张成内使用该结论。一般超平面在该张成内的截点仍张满所取超平面，因为两份超平面形式在整曲线上的同一次数除子若彼此包含，则比值为常数。张成为平面时直接用截线，此时 $s=1$。原曲线为直线已被属界排除。

## 3　曲线情形的严格下降

由 (2)，
$$
                \delta>s(s+2N),\qquad 2\delta>sd .
$$
第 1 节给出一份次数 $s$ 的整曲面 $W\supset Z$。它不能整个落在 $V_d$ 中，因为一般超平面切出一条次数 $s<d/2$ 的整曲线，这同上一节的属下界和一般平面投影所得的属上界矛盾。

按正整数 $\delta$ 归纳。若 $V_d\cdot[W]$ 除一份 $Z$ 外还有非空余部，其总次数为 $sd-\delta<\delta$，故不含第二份 $Z$。任取其中一枚整曲线 $Z'$，按归纳它必是 $V_d$ 同某一份整曲面 $W'$ 的完整交循环。因 $Z'\subset W$，而 $W$ 可用次数至多 $s<d$ 的方程在集合意义切出，第 102 页的 Bézout 论证迫使 $W'\subset W$。二者同维，故相等，矛盾。于是交循环只有一份 $Z$，并得 $s=\delta/d$。从最小正次数起用相同论证即成立，无须先指定归纳的首个可行曲线。唯一性亦由低次方程确定。一般点交重数一表示局部一维整环被单个参数切成域，所以该处正则且横截。

## 4　所有正维数

对任一 $Z$ 取 $m-1$ 张一般超平面，得到次数 $\delta$ 的整曲线。此曲线仍位于同一张 $V_d$，故第 3 节给出一份次数 $s=\delta/d$ 的整曲面。再用一张一般超平面，截出的 $\delta$ 个点在一条次数 $s$ 的整曲线上。曲面本身在先前的各超平面内，可用同一低次方程论证，或由一般截点所在的互补空间各线性式直接检验最后这条曲线。一般旗给一般互补线性空间。因 $sd>s^2+ms$，第 1 节把 $Z$ 放到一份次数 $s$ 的不可约 $m+1$ 维簇 $W$。

$W$ 不能含于 $V_d$，理由仍是它会给出次数 $s$ 的低次曲线。于是 $V_d$ 同 $W$ 的交循环含 $Z$，而 $sd=\delta$。故它恰为一份 $Z$，同样有唯一性和泛横截性。证毕。

本页对完整线性系很一般成员作断言。若需要把固定 $d,N$ 时的量词从很一般改为一般，可对有限个次数与维数使用 Chow 簇的可构造性。本页的后续应用不依赖这一更换。
