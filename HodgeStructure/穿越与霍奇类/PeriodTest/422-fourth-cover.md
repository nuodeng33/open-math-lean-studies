# 422　四盖的光滑模型没有全纯一次式

沿 [421](./421-norm-crossings.md)。取 $Q$ 上线丛 $\mathcal O_Q(r,r)$，对 $\Delta=(P_+P_-=0)$ 作循环四盖。因有重数一的分量，它的函数域确为四次扩张。下证其任一光滑射影模型 $\widehat Y$ 都满足
$$
                             H^1(\widehat Y,\mathcal O)=0.             \tag{1}
$$

## 一　将次数压到四个角上的有限喷射

记 $H$ 为 $Q$ 的 $(1,1)$ 类，$\mu:S\to Q$ 为下节选取的对数解消。取上述盖在 $S$ 上正规化。由 [Viehweg 2.3(a)(b)](https://page.mi.fu-berlin.de/esnault/books/vibuch.pdf#page=61)，正规盖只有有理奇点，结构层直像各项为
$$
         \mathcal O_S\left(-jr\,\mu^*H+
                              \left\lfloor\tfrac j4\mu^*\Delta\right\rfloor
                     \right),\qquad 0\le j\le3 .
$$
也可逐图核实。在简单正规交叉的局部标架上取单位的四次根后，方程为 $z^4=x^a y^b$。在 $x=X^4,y=Y^4$ 的光滑图上取 $z$ 为 $X^aY^b$ 乘任一四次单位根；各份正规化就是相应稳定子的有限商，因不变子环正规，且函数域由固定子群恰给所用分量。故只有商奇点，皆为有理奇点。第 $j$ 字符的有理函数以 $z^j$ 为基。乘上底的有理系数后，沿两轴整的条件正允许底系数至多有 $\lfloor ja/4\rfloor,\lfloor jb/4\rfloor$ 阶极点，其它位置不许有极点。正规性让这些余维一的条件给尽该层，合并标架恰得上式。

所以只需消去各项一次上同调。$j=0$ 由 $S$ 有理即得。其余由曲面 Serre 对偶、投影公式及 [Lazarsfeld，Theorem 2.3 局部消失](https://www.math.stonybrook.edu/~roblaz/Reprints/Lazarsfeld.PCMI.Short.Course.MI.pdf#page=11)，等价于
$$
           H^1(Q,\mathcal O_Q((jr-2)H)\mathcal J_j)=0,\qquad
           \mathcal J_j=\mu_*\mathcal O_S
                (K_{S/Q}-\lfloor\tfrac j4\mu^*\Delta\rfloor) .       \tag{2}
$$
这里直接用到局部消失的假设为光滑复射影底、有效有理除子和对数解消。由 421，$\mathcal O/\mathcal J_j$ 只支撑在四个角。

## 二　四处同一上界

在每个角先吹一次，再沿两对切向各自继续逐点吹起直至总变换简单正规交叉。421 中 $L=1$ 时只要第一次。$L>1$ 时沿 $x=0$ 的两支局部写成 $x=c_\pm y^L+\cdots$，$c_\pm$ 非零相反。第 $s$ 枚例外可用 $x=y^s z$，$1\le s\le L$；在 $s=L$ 处分开并横截例外，原来沿 $y=0$ 的一对在另一图同样处理。两张表的 $s=1$ 是同一枚例外。因接触处在当前例外的一般坐标片、避开更老的例外，这些吹起已够。

第 $s$ 处赋值满足
$$
        v(x)=s,\quad v(y)=1,\quad
         v(K_{S/Q})=s,\quad v(\Delta)=2s+2 .
$$
最后一式按两支各给 $s$、另两支各给一计算，$L=1$ 时直接取点重数四。对 $f\in\mathfrak m^c$，$v(f)\ge c$，只须核
$$
                         c+s\ge\left\lfloor\tfrac j4(2s+2)\right\rfloor.
$$
故可对 $j=1,2,3$ 分别取 $c=0,1,m+3$，因为 $s\le2m+3$。严格变换的各行系数都小于一，不另添条件。结论是在各角
$$
             \mathcal J_1=\mathcal O,\qquad
             \mathcal J_2\supseteq\mathfrak m,\qquad
             \mathcal J_3\supseteq\mathfrak m^{m+3}.
$$

## 三　插值

恰因四点排成 $2\times2$，$\mathcal O_Q(k,k)$ 在四点同时给满模 $\mathfrak m^c$ 的所有值，只需 $k\ge2c-1$。在两边的射影直线上各自对两点作重数 $c$ 插值再张积，即给到四角的矩形商 $(x^c,y^c)$，该商再满到所需的总阶商。此处 $x,y$ 可取两个射影坐标的局部差，幂理想 $\mathfrak m^c$ 不依赖原局部参数的选法。

$j=3$ 时 $k=3m+4\ge2(m+3)-1$，包括 $m=1$ 的等号。$j=2$ 时 $2m+2\ge1$，$j=1$ 不用插值。再由 $H^1(\mathcal O_Q(k,k))=0$ 就得 (2)，从而 (1)。
