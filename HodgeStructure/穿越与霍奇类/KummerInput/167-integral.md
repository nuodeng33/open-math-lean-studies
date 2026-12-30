# 稠密的一批特殊点，可以把本原行列式的整倍数也固定下来

设 $(S,h)$ 是平方二极化复 K3，$\Lambda=H^2(S,\mathbb Z)$，$T=h^\perp\subset\Lambda$，以一份定向整基的无除数交替和记
$$
      \delta_h=\operatorname{Alt}_{21}(e_1\otimes\cdots\otimes e_{21}),
             \qquad
      \operatorname{Alt}_m=\sum_{\sigma\in\mathfrak S_m}
                         \operatorname{sgn}(\sigma)\sigma .
$$
以下在同一份十九维参数的局部周期球上论证。

**手证结论。** 有一批解析稠密的 Picard 数 20 的特殊点，使 **$\delta_h$ 本身** 为整代数循环类。整系数容许正负号，等式表示整 Betti 类的相等，不主张 Chow 群内换定向的关系。此处数字不随超越格的判别式增长。没有提供次数有界的有效循环。

## 一　稠密逼近时保住原始正交方格

用 K3 的整格
$$
             \Lambda=U^3\perp E_8(-1)^2 ,
$$
取 $h=e_0+f_0$ 在第一份双曲面。因 h 原始且平方二，这一标记可由 Eichler 判据取得。全体周期可在 $T_\mathbb C$ 中写成各向同性线，取 $\sigma$ 使 $\sigma\cdot\overline\sigma>0$。先用 $\mathbb Q(i)$ 有理点逼近任意给定周期。确实取第二份双曲面 e、f，在 $\sigma\cdot f\ne0$ 的稠密开部可写
$$
       \sigma=e-\tfrac12(z\cdot z)f+z,\qquad z\perp e,f,h .
$$
用 $\mathbb Q(i)$ 坐标逼近 z 即可。乘整数清分母后，得到

$$
               \sigma_0=x_0+\mathrm i y_0,\qquad
             x_0^2=y_0^2=2q_0>0,\quad x_0\cdot y_0=0 ,
$$
其中 $x_0,y_0\in T$。此时两向量生成的子格**未必本原**。为了在后面使用整等距，需要再做一次逼近。

在两份 $E_8(-1)$ 内各取三枚相互正交的根，分别记为 $a_j,b_j$，$1\le j\le3$。例如在通常的八维坐标中用三个彼此不交的坐标对之差。三根张成 $A_1(-1)^3$，在每份 $E_8(-1)$ 内均为本原子格。因为它的判别式群中非零元的代表平方模二只能是 $-1/2,-1,-3/2$，没有非零各向同性元，故不能有真偶上格。

取一份非零整三元组 c，其系数互素且满足
$$
           \sum_{j=1}^3 c_j\bigl(\sigma_0\cdot(a_j+\mathrm i b_j)\bigr)=0 .
$$
这只需解两条有理齐次线性方程，再清分母除公因子。令 $u=\sum c_j a_j,\ v=\sum c_j b_j$。它们位于两个不同的整直和项中，均本原，因此组成一个本原二标架，且 $u^2=v^2<0,\ u\cdot v=0$。正定平面 $\langle x_0,y_0\rangle$ 与负定平面 $\langle u,v\rangle$ 无交，故四向量有一枚非零四阶整子式 M。

取正整数 t 沿 $|M|$ 的倍数趋于无穷，置
$$
             x=t x_0+u,\qquad y=t y_0+v .
$$
$\sigma_0$ 和 $u+\mathrm i v$ 各向同性且互相正交，所以
$$
                      x^2=y^2=2q>0,\qquad x\cdot y=0
$$
对充分大 t 成立。还对每个素数 p 都有 $x,y$ 模 p 线性独立。

* $p\mid M$ 时，它们就是 $u,v$ 的约化，本原性保证独立。
* $p\nmid M$ 时，把 $x_0,y_0$ 与 $x,y$ 放入同一四阶子式，值仍为 M。

由整 Smith 标准形，$\mathbb Z x+\mathbb Z y$ 在整个 $\Lambda$ 内本原。所得周期 $[x+\mathrm i y]$ 趋于 $[\sigma_0]$。在任一给定的极化周期球内先选内部的 $\sigma_0$，再令 t 充分大，故上述周期稠密。在这些点，正二平面为有理平面，故 Picard 数为 20，超越整格恰为
$$
                  \mathbb Z x\perp\mathbb Z y
                         \ \simeq\ \langle2q\rangle^{\oplus2}.       \tag{1}
$$
这里没有断言全部 $q$ 都能给出平方二丰沛极化。留在实际周期球内保证了这一点。

## 二　先在全格上恢复一块无分母的四槽体积

由 [Morrison 推论 2.10(i)，依据 Nikulin 格嵌入定理](https://web.math.ucsb.edu/~drm/papers/k3Picard.pdf#page=8)，(1) 的本原嵌入在 K3 格的整等距下唯一。因此重标全格可令
$$
 \Lambda=(U_1\perp U_2)\perp L,\quad
      L=U_0\perp E_8(-1)^2,\qquad
              x=e_1+q f_1,\quad y=e_2+q f_2 .
$$
这是一次新的标记，**不能同时要求原丰沛 h 还在 $U_0$ 中**。只需十八维幺模格 L 的每个整基元都是除子类，因为它们与周期正交。

在前两份双曲面取整等距 g，
$$
      e_1\mapsto e_2,\quad e_2\mapsto-e_1,\qquad
      f_1\mapsto f_2,\quad f_2\mapsto-f_1 ,
$$
在 L 上取恒等。它将 $x,y$ 同时旋转四分之一圈，是整 Hodge 等距。它未必保持极化。下面说明它在二阶上的矩阵由**整系数**代数对应给出。

取正号或负号使 $\pm g$ 将正锥的指定支送回自身。$\pm g(h)$ 不在任何负二根墙上，因为 h 丰沛且 g 保持代数格。按 [Huybrechts 第八章推论 2.9](https://www.math.uni-bonn.de/people/huybrech/K3Global.pdf#page=150)，复合有限个负二根反射即可把该像变成丰沛类。由强 Torelli 定理，复合后的 Hodge 等距由一份同构诱导。反射 $z\mapsto z+(z\cdot C)C$ 用对角线加 $C\times C$ 实现，均为整对应，反射自逆。复合并还原整体符号，即得 g。减去两个点类分量只需减去 $S\times\{o\}$ 和 $\{o\}\times S$ 的整数倍。也可直接在两端复合整二阶投影。

由 L 幺模，其恒等对应由十八个除子基和逆交阵的整系数给出。再减去这一项，得到 $U_1\perp U_2$ 上的二槽张量
$$
           A=e_1\otimes f_2-f_2\otimes e_1
                          +f_1\otimes e_2-e_2\otimes f_1,
$$
或其负号，视图的作用方向而定。A 因此为整代数类。

直接对两份 A 取全交替会多一份因子八。为保留整系数，改用三项
$$
                    A_{12}A_{34}-A_{13}A_{24}+A_{14}A_{23}.         \tag{2}
$$
由 $A^{\mathrm t}=-A$，这份张量对每个相邻换位变号，故为四槽交替张量。其中
$e_1\otimes f_2\otimes f_1\otimes e_2$ 的系数恰为一，来自第一项。故它是整基 $(e_1,f_2,f_1,e_2)$ 的无除数交替体积。这里各槽是偶次上同调，置换没有额外的奇次换号。

## 三　从全格取回原极化的本原生成元

取 L 的一份整基 $l_1,\ldots,l_{18}$。将 (2) 与这些除子依次外积。每添一个新槽，只对新槽可以插入原来队列的各个位置按置换符号相加，无需再对旧槽作一遍全交替。具体地，将 $w_1,\ldots,w_s$ 的无除数交替和与 $w_{s+1}$ 作外积，逐位置 $j=1,\ldots,s+1$ 插入后乘 $(-1)^{s+1-j}$。每个 $(s+1)$ 槽的排列恰有一个来源。由归纳，得到整代数类
$$
            \delta_\Lambda=\operatorname{Alt}_{22}
              (e_1\otimes f_2\otimes f_1\otimes e_2\otimes
                                  l_1\otimes\cdots\otimes l_{18}).
$$

$\Lambda$ 幺模且 h 本原，故有一向量 $z\in\Lambda$ 满足 $z\cdot h=1$。于是 $\Lambda=\mathbb Z z\oplus T$ 为整模分解。$\delta_\Lambda$ 与由 z 和 T 的一份整基取的无除数交替和只差符号，因为换基行列式为 $\pm1$。将第一槽与 h 配对并推下，只有第一槽正好是 z 的项保留，所得恰为 $\pm\delta_h$。

这一步的 z 不必是除子，也没有把它作为代数对应使用。真正的操作只有与 h 相交再推出。整系数与交替和的符号均已保留，故证毕。

## 四　临界预算现在可否固定目标倍数

在[第 160 份](./160-threshold.md)与[第 166 份](./166-endpoint.md)中，若只要求行列式投影，稠密特例的右侧可以令所有样点的 $[\beta_s]$ 都严格为同一个整平坦截面 $\delta_h$。若还要同时检出额外除子，仍可用
$$
                         [\beta_s]=\delta_h+v_s\boxtimes h^{\boxtimes20}
$$
而不改变行列式系数。将这些输入换成第 150 份的丛后，行列式项在 $c_{21}$ 中的系数严格为 $20!$，在 $z_{21}$ 中严格为一。

上面的构造没有给出除子次数、高扭阈值或总判别式在全体样点上的绝对上界。稠密点上同一整类都有代数实现，仍不够用 Hilbert 概形的可数并论证推出极一般代数性。
