# 501　指定谱环与其共轭给出属五曲线，三点不容许代数连续移动

沿 [495](./495-ellipse-curve.zh.md)。在 $x=\mathrm i/2+e^{\mathrm i\theta}$ 上有
$$
                \bar x=\varphi(x)=-\mathrm i/2+\frac1{x-\mathrm i/2}.
$$
取光滑射影曲线 $E,\bar E$，二者的 $x$ 坐标均以 $0,\pm\mathrm i,\infty$ 为简单分歧值。定义
$$
        B=\{(P,Q)\in E\times\bar E:\ x(Q)=\varphi(x(P))\}.
$$

## 一　对称积中没有经有理基底移动的三点

$\varphi$ 在 $0,\mathrm i,-\mathrm i,\infty$ 的值分别是 $3\mathrm i/2,-5\mathrm i/2,\mathrm i/6,-\mathrm i/2$。故两份二盖的分歧值不交，纤维积光滑。两二次函数域不同，故 $B$ 连通。它到 $E$ 二重覆盖，在八枚点简单分歧。于是
$$
                            g(B)=5.
$$
$B$ 没有次数 $e\le3$ 的非常值映射至 $\mathbf P^1$。否则合并该映射及到 $E$ 的二盖，得
$$
                       B\longrightarrow E\times\mathbf P^1 .
$$
到像的次数整除二和 $e$。若次数为二，则 $e=2$，像的正规化到 $E$ 及球面均一次，不可能。若次数一，记 $A=E\times\{\mathrm{pt}\}$，$D=\{\mathrm{pt}\}\times\mathbf P^1$。由两个投影次数及 Künneth，像的数值类为 $2A+eD$，典范类为 $-2A$。故由伴随公式像的算术亏格为 $1+e\le4$，不足以容纳亏格五的正规化。

因此有效三点除子到 $\operatorname{Pic}^3(B)$ 的 Abel 映射逐点单射。若两份不同除子线性等价，消去公因子后的比函数就给次数至多三的非常值映射。于是给定任意光滑连通复射影 $T$ 且 $H^1(T,\mathbf Q)=0$，所有
$$
                            T\dashrightarrow \operatorname{Sym}^3 B
$$
都为常值。事实上合成到 Picard 簇的有理映射必常值，因非恒定时可取在某处拉回非零的平移不变全纯一次形式，拉回在 $T$ 上余维一处均正则，故全局延拓，与 $H^1=0$ 矛盾。此证同样适用于一、二点。

## 二　无需预先把无序点组配对

在 $V=\operatorname{Sym}^3E\times\operatorname{Sym}^3\bar E$ 取紧实子集
$$
              K=\{(D,\bar D):D\text{ 是支撑于 }\ell
                                             \text{ 的有效三点除子}\}.
$$
若一份 $T\dashrightarrow V$ 的有理映射在一批 Zariski 稠密参数上取值于 $K$，则该映射为常值。核对如下。

按两个投影，$\operatorname{Sym}^3B\to V$ 是有限到其像的射影映射，因为每个纤维至多涉及有限种配对。每个 $K$ 中的点都有唯一的几何原像。确实 $x$ 在 $\ell$ 上单射，在其共轭上也单射，又因 $\bar x=\varphi(x)$，只能将每枚 $P$ 与 $\bar P$ 匹配，重复点无额外选择。

取给定有理映射的像闭包 $T'$。它包含在上述有限映射的像内。将 $T'$ 的逆像约化，略去不支配的分量及其像。特征零下，在 $T'$ 的一份稠密开部上这张有限映射平展，几何纤维点数等于一般次数。该开部含 $K$ 中的点，所以次数为一。于是原映射可有理地提到 $\operatorname{Sym}^3 B$，按第一节只能常值。

这就把完全落在一枚实圈上的三点标记和任意薄邻域内的三点标记区别开。对每个固定正管宽，[499](./499-ellipse-order.zh.md) 已有实际代数实现。下两页要去掉“极限中的有理映射可能在全部需要的位置不定”这一漏洞。
