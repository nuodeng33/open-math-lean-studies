# 幺幂输入不必来自椭圆。一次平移把两个原李代数的外张量全数读回

沿 [268](./sum-pencil-additive.md) 两张非平凡不可约复局部系统，均在无穷光滑，相遇值互异。现要求两张各自**所有局部单值幺幂**，不限制 Jordan 块。写 $V=V_1\otimes V_2$。分别以 $G_1,G_2,G$ 表示两张原系统及 (1) 中 $H$ 的普通单值复 Zariski 闭包，$\mathfrak g_1,\mathfrak g_2,\mathfrak g$ 是其李代数。将只用 268 的单平移。

三群均连通、半单且所给表示不可约。前两群由幺幂生成。第三群由相遇经线生成，按 266 第三节每枚经线 $M$ 差恒等的像在 $J_{ad}$ 像内，其在 $J_{ad}$ 上作用为 $T_a T_d$，仍幺幂。这里两点来自不同张。不可约由 268；半单性因不可约群约化，且行列式恒一。

## 一　同一个 $N$ 的两侧标架

用 268 大平移处的 $N=\tau b$，$b:H\to V$ 满、$\tau:V\to H$ 单、$b\tau=0$。平移大圈作用 $1\pm 2N$，故 $N\in\mathfrak g$。定义
$$
 \mathcal D=\{ b A\tau:A\in\mathfrak g\},\qquad
 \mathcal J=\{ P\in\operatorname{End}V:\tau P b\in\mathfrak g\}.
$$
这两空间均在 $G_1\times G_2$ 的自然共轭作用下稳定。

具体地，在 $G$ 中看中心化 $N$ 的元素 $g$。有 $g\tau=\tau R,\ bg=Rb$，$R$ 唯一。按 268 第二节，第一张缩小后，让盘心绕第二张，可在 $R$ 中见到第二张全部原单值，第一张固定。简称缩小只用于识别同伦类，需核实缩回后同一 $N$ 和同一标定仍适用：

* 取第一张近零尺度至原尺度的紧路径，避开各相遇值相等。用沿路一致够大的 $t$ 作基参数。此时两组点始终在两张固定不交的盘内，盘内上各自的仿射标定变化，边界及盘间外部的系数按无穷截面标定。具体可把第一张标记全放在以 $t$ 为心、半径为各尺度下最大标记模以上的圆盘。其边界作逆仿射后一直在包全部原标记的圆外，沿无穷处平凡；同理第二盘。用盘内余边定义的 $\tau$ 和边界读数 $b$ 均保持。路径上平滑参数是带互异删点的 $t$ 平面族，故所用闭路可搬回原平移轴。
* 交换两张，先换公共坐标 $x\mapsto x-t$，平移参数换 $-t$。沿同类路径缩小第二张，再让其盘心绕第一张。改用第二盘的连接和边界分别为 $-\tau,-b$，因边界值相反，盘内余边之和为全局余边。故这也在同一标定的 $R$ 中给出第一张全部原单值。

两种作用合并即得稳定性。

## 二　用碰撞直接提取 $\mathfrak g_1\otimes\mathfrak g_2$

任取 $a,d$ 各在一张的实际标记，按 268 的路径使第一张成小盘，末圈为 $a$，紧邻第二张的 $d$。以该处的读数（或沿引路搬回后同一读数）写 $M-1=J D$，其中 $J=J_{ad}$，$D(A)=\partial_d A_a-\partial_a A_d$。公式 266(3) 给
$$
 bJ=1,\qquad D\tau=-\partial_a\partial_d,\qquad
 DJ=(T_aT_d-1)|_{\partial_a\partial_d V}.
$$
令 $X=\log T_a,\ Y=\log T_d$，作用在各自因子，均幂零。二者是原来小圈对数在各自群下的共轭。代入有限截断的形式幂级数，
$$
 b(\log M)\tau
       =-\frac{X+Y}{\exp(X+Y)-1}\,(\exp X-1)(\exp Y-1).
\tag{1}
$$
首因子按常数一的级数取值，不需 $X+Y$ 可逆。此式也由
$b(M-1)^{k+1}\tau=-(T_aT_d-1)^k\partial_a\partial_d$
逐项得到。若经线取逆，整体变号无碍。

由 Jacobson–Morozov 定理，在 $\mathfrak g_1$ 内有元素对 $X$ 的伴随作用为 $2X$，第二张对 $Y$ 同理。这两个作用在 $\operatorname{End}V$ 上交换并保持 $\mathcal D$。式 (1) 右端的 $X^i Y^j$ 为联合本征值 $(2i,2j)$ 的向量。用有限多点插值取出 $(2,2)$，得 $XY\in\mathcal D$。

两个李代数各为简单理想之和。任一简单理想在某个相应原小圈对数上投影非零，否则全部原小圈在该简单因子的伴随表示上都平凡，不可能生成稠密群。任选一对简单理想，给两张各选一枚这样的点，前段的 $XY$ 在这对理想的外张量上投影非零。这里把 $\mathfrak g_1\otimes\mathfrak g_2$ 按两边在原空间的忠实实现嵌入 $\operatorname{End}V$，它的这些直和项为两群作用下两两不同构的不可约模。因此
$$
                         \mathfrak g_1\otimes\mathfrak g_2\ \subseteq\ \mathcal D .
\tag{2}
$$

## 三　可以反向插入的算子

$I_V\in\mathcal J$。给 $P,Q\in\mathcal J,\ A\in\mathfrak g$，记 $D=bA\tau$。由 $b\tau=0$，
$$
    [\tau P b,[A,\tau Q b]]=\tau(PDQ+QDP)b.
$$
故 $\mathcal J$ 包含 $\mathcal D$，且
$$
      P\in\mathcal J,\ D\in\mathcal D
             \quad\Longrightarrow\quad PD+DP\in\mathcal J .
\tag{3}
$$
只需这个线性闭性，无需 $\mathcal J$ 对任意两项的乘法封闭。
