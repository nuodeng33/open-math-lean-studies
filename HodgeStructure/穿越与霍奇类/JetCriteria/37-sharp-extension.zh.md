# 有任意预定阶的横向延拓却没有真正截面的例子，次数在平方量级

**独立手证。** 以下分别检验三件事。

* [第 36 份](./36-all-dimensions.zh.md)中实际子簇延拓的平方次数级不能统一提高到 $d^{2+\eta}$，即使允许常数依赖原簇。
* [第 34 份](./34-determinant.zh.md)中连同指定生成元一起延拓的 $m d^2$ 级别在所有厚度上都达到，连秩一都可能如此。
* 实际子簇延拓和上同调读数的代数性有区别。下例的读数完全代数。

## 1　构造任意预定厚度的截面

给定 $k\ge1$，取
$$
 X=\mathbb P^1\times\mathbb P^{k+1},\quad
 L=\mathcal O(1,1),\quad d\ge k+1,\quad m\ge2,\quad
 M=\mathcal O(0,md).
$$
记两个超平面类为 $u,v$。取一般光滑 $B=(f=0)\in |L^d|$。投影 $B\to\mathbb P^{k+1}$ 有限，因在第一因子上展开所得 $d+1$ 个 $d$ 次系数没有公共零点。故 $M|_B$ 丰沛且全局生成。

考虑同时限制到 $mB$ 和 $B$ 的正合列。由自然性，连接映射之间的比较为
$$
\begin{array}{ccc}
 H^0(mB,M|_{mB})&\stackrel{\partial_m}{\longrightarrow}&
 H^1(X,M(-mB))\\
 \downarrow &&\downarrow\ \cdot f^{m-1}\\
 H^0(B,M|_B)&\stackrel{\partial_1}{\longrightarrow}&
 H^1(X,M(-B)).
\end{array}
$$
上面一行满射，因 $H^1(X,M)=0$。右竖箭头为
$$
 H^1(\mathbb P^1,\mathcal O(-md))\to
 H^1(\mathbb P^1,\mathcal O(-d))\otimes
 H^0(\mathbb P^{k+1},\mathcal O((m-1)d)).
$$
它非零。任取一点 $y$ 使 $f_y=f(\cdot,y)$ 非零，在第二因子处评价，乘法的对偶是在二元形式上乘 $f_y^{m-1}$，
$$
 H^0(\mathcal O_{\mathbb P^1}(d-2))\to H^0(\mathcal O_{\mathbb P^1}(md-2)).
$$
这是非零单射，因 $d\ge2$。故存在 $s_m\in H^0(mB,M|_{mB})$，其限制 $s$ 满足 $\partial_1(s)\ne0$，特别 $s$ 不来自 $X$。

将 $s_m$ 加上任意从 $X$ 来的一般截面。其限制的零集 $Z$ 是光滑不可约 $k$ 维簇。确实由 $s$ 与全部环境截面生成的线性系无基点，Bertini 给光滑，一般成员可把 $s$ 的系数归一到一。丰沛除子的连通性给不可约性。连接映射值不变。仍记修改后的截面为 $s_m,s$。置
$$
 Z_m=V_{mB}(s_m),\qquad Z=V_B(s).
$$
因为 $s$ 在 $B$ 上为正规元，$s_m$ 在 $mB$ 上亦为正规元。在 $Z$ 处任选局部提升 $g$，则
$I_Z=(g,f)$，$I_{Z_m}=(g,f^m)$，且 $g,f$ 横截。特别每个例子都满足第 36 份的一阶分裂条件。

## 2　不存在实际延拓

$Z$ 的次数恰为
$$
   \deg_L Z = \int_X (mdv)d(u+v)^{k+1}=(k+1)m d^2.
$$
若不可约约化 $(k+1)$ 维子簇 $W\subset X$ 满足 $W\cap B=Z$，则 $W$ 是 Cartier 除子，$\mathcal O_X(W)|_B=M|_B$。映射 $\operatorname{Pic}(X)\to\operatorname{Pic}(B)$ 单射，因为 $\dim X\ge3$，可由弱 Lefschetz 和 $\operatorname{Pic}(X)=\mathbb Z^2$ 直接核对。故 $\mathcal O_X(W)\simeq M$。定义 $W$ 的截面限制后与 $s$ 只有常数倍差异，与 $\partial_1(s)\ne0$ 矛盾。

同时可以把 $s_m$ 加在 $M|_{mB}$ 的全部环境生成元后面，作为一份标记商。若该标记商在任一包含 $B$ 的开邻域延拓，因补集至多有限且 $X$ 光滑，线丛和截面都能延到 $X$。前者用 Cartier 除子取闭包，后者用正规簇上的 Hartogs。上述 Picard 单射又给矛盾。若 $k\ge2$，这正落在第 34 份的维数范围，行列式代价等于 $(k+1)m d^2$，常数与 $m,d$ 都无关。此处单独的线丛本来就来自 $X$，失效的是带标记生成元的延拓。

## 3　回到中间维数和射影空间

设 $p=k+1$。将 $X$ 作为线性子乘积嵌入
$$
 Y=\mathbb P^1\times\mathbb P^{2k+1},\qquad \dim Y=2p,
$$
将 $B$ 提升到 $Y$ 上的光滑 $(d,d)$ 截面 $D$。可一开始取一般 $D$，因双齐次方程限制到 $X$ 满射。$Z\subset D$ 及 $Z_m\subset mD$ 仍是一般问题的维度和横向延拓形式，只需把切出 $X$ 的线性方程添进 $(g,f^m)$。

若有不可约约化 $W\subset Y$ 使 $W\cap D=Z$，则 $\deg W=e/d$。若 $W$ 未落在 $X$ 内，取第二槽的一份线性方程，通过 $X$ 而不含 $W$。其在 $W$ 上切出的次数至多为 $\deg W$，因为 $L-(0,1)$ 为 nef。却包含次数 $e$ 的 $Z$，与 $d>1$ 矛盾。故 $W\subset X$，再用第 2 节。这证明中间维数版本的平方增长级也不能提高。

同样将 $X$ 取 Segre 嵌入 $\mathbb P^{2k+3}$，提升到一般光滑 $d$ 次超曲面并保留 $Z_m$。当 $d>2$ 时，Segre 二次方程使任何可能的 $W$ 也必在 $X$ 内，故射影空间版本也有反例。

## 4　为何这不是霍奇反例

在 $Y$ 上，定义 $X$ 的 $k$ 份 $(0,1)$ 方程与 $s_m$ 给出 $Z_m$。虽 $s$ 不可延，$M$ 仍然来自 $Y$。在 $K_0(mD)$ 中由 Cartier 除子序列及 $X$ 的 Koszul 分辨，
$$
 [\mathcal O_{Z_m}]
    = (1-[\mathcal O(0,-md)])(1-[\mathcal O(0,-1)])^k\big|_{mD}.
$$
所以高次时第 $p$ 项普通读数是 $md\,v^{k+1}$，完全代数。本篇确定了**要求原样延拓给定子簇**的增长级。按总目标允许重新选择代表时，这个例子本身不提供二次下界。
