# 157　在二十次乘积仍非零、所有幂迹却消失的变形障碍

沿用[156](./156-rigid-block.md)的中心、$d=42$、$\sigma$ 与 L。设
$$
               K=H^1(T_S)_{\mathrm{pol}}
$$
为保持极化的十九维切空间，映到 X 的共同切向。对一个完美复形 F，写
$$
               a_F(\kappa)=\iota_\kappa\operatorname{At}(F)
                         \in\operatorname{Ext}^2_X(F,F)
                        \qquad (\kappa\in K).
$$
使用普通 Atiyah 类的约定，整体号或固定非零归一化不影响结论。这是沿 $\kappa$ 的一次延拓障碍，见[Huybrechts–Thomas](https://arxiv.org/abs/0805.3527)。乘法用 Yoneda 乘积。该构造是恒等函子到二次平移的自然变换，因而与任何齐次态射交换，尤其不同 $\kappa$ 的这些类彼此交换。具体地，光滑情形的 Atiyah 类由对角线的一次加厚扩张给出，复合 Kodaira–Spencer 类后得到一份对角核到其二次平移的态射。对任意对象及对象间态射同时作用就得自然性，不涉及高阶交换的额外假设。

**结论。** 第 156 份的 $B_0,B_1$ 可取成同时满足以下加强。

* $a_{B_0}(\kappa)=0$，而在 $B_1$ 上，对 $1\le j\le10$，自然的乘法映射
$$
                    \operatorname{Sym}^j K\to
                       \operatorname{Ext}^{2j}(B_1,B_1)
$$
  单射。对一般 $\kappa$，$a_{B_1}(\kappa)^{20}\ne0$。
* 对所有 $j\ge1$ 及任意 $\kappa_1,\ldots,\kappa_j$，有
$$
           \operatorname{tr}\big(a_{B_i}(\kappa_1)\cdots
                            a_{B_i}(\kappa_j)\big)=0
              \quad\text{于 }H^{2j}(\mathcal O_X)\quad (i=0,1).
$$
  而且 $B_1$ 上任意二十一枚的乘积本身都为零。因此一般方向的幂零指数恰为二十一。

## 一　一张图上的乘法

在 $S^2$ 上取 $G=\mathcal O_{\Gamma_\sigma}$。对角移动的 $\kappa$ 给出 $a_G(\kappa)$。自 Ext 的局部到整体乘法谱序列为
$$
 E_2^{p,q}=H^p(S,\textstyle\bigwedge^q T_S)
                    \ \Longrightarrow\ \operatorname{Ext}^{p+q}(G,G).
$$
这是正则嵌入的 Koszul 计算，法丛按第二投影识别为 $\sigma^*T_S$，再用 $d\sigma$ 识别为 $T_S$。二次障碍处于过滤至少一，且其 $(1,1)$ 项为
$$
                           \mu(\kappa)=\sigma^*\kappa-\kappa .
$$
确实 $\kappa$ 是切向导子的 Čech 一余圈，收缩 Atiyah 类的局部一次 Ext 部分，在图理想的每条局部方程上就是导子作用后限制到图。也可以用图的 Koszul 复形，第一微分的矩阵逐项取微分给出该局部 Atiyah 分量。从两处导子取法向差并用 $d\sigma$ 识别便得上式，至多差固定号。其余二次分量只可能在过滤二。$(1,1)$ 处没有可能的高阶微分，故该读数在收敛后仍有效。

由第 156 份，$\mu$ 在 K 上可逆。两枚障碍的乘积落在唯一顶格 $(2,2)$，该格也无进出微分，乘积在此格的值为
$$
          \pm\,\mu(\kappa)\wedge\mu(\lambda)
                               \in H^2(\textstyle\bigwedge^2 T_S).
$$
用全纯二式识别后，它来自本原 $(1,1)$ 空间的非退化交型，因而是非退化对称双线性配对。特别地一般方向的平方非零。

## 二　十个互相独立的二次位置

取 $q\ne p_{21}$，置
$$
             Y=\Gamma_\sigma^{\times10}\times\{q\}\subset S^{21}.
$$
这与第 156 份的 $Z_*$ 不相交。令该篇的 $F_1$ 额外直和 $\mathcal O_Y\oplus I_Y$，$F_0$ 额外直和 $\mathcal O_X$。两份整 K 类仍相同。额外项与 $T(3)=\mathcal O_{Z_*}(3)$ 间所需的一次 Ext 仍零，因为在其支撑附近额外项是结构层。于是该篇的全阶不可延拓结论原样保留。

在 $\mathcal O_Y$ 上，Atiyah 类的外张量 Leibniz 法则给障碍为十个图分量之和。点项为零，因为光滑曲面的点沿任意一次变形均可延拓。由 Ext 的 Künneth 公式，取 j 枚障碍的乘积，$j\le10$，只读指定 j 个不同图位置各占 Ext 次数二，其余次数零的分量。这给 j 枚一次读数的对称张量和。各单位置映射单射，特征零下对称化单射，故第一个结论在本直和项上成立。

若把同一枚一般方向乘二十次，读十个图各占次数四的分量，则得到
$$
                  \frac{20!}{(2!)^{10}}\,
                       (a_G(\kappa)^2)^{\boxtimes10}\boxtimes1\ne0 .
$$
直和的障碍逐块作用，因而两个结论都传到 $F_1$。

## 三　非零乘积会穿过每次取核

在第 156 份的每一步
$$
                      0\to T\to D\to F\to0
$$
中 D 为足够负的线丛直和。令 e 为此列的连接态射。对 j 次齐次多项式 f，若 $f(a_T)=0$，自然性给 $e\circ f(a_F)=0$。但是
$$
               \operatorname{Ext}^{2j}(F,D)=0\qquad (1\le j\le20)
$$
可在每一步按 Serre 对偶和高次消失事先要求，因为 $42-2j>0$。所以连接映射在这些次数上单射，$f(a_F)$ 亦零。末步的归一化列先退扭成上述形式。所有极化线的障碍为零，其扭转不影响结论，对偶则将障碍改成负转置。因而这些非零及单射结论均到达 $B_1$。

## 四　所有幂迹和最高幂

对任意向量丛 E 及上述切向，
$$
       \operatorname{tr}\left(a_E(\kappa_1)\cdots a_E(\kappa_j)\right)
              = \iota_{\kappa_1}\cdots\iota_{\kappa_j}
                                \operatorname{ch}_j(E)
$$
至多差所选 Atiyah 归一化对应的固定非零倍数。确实用曲率代表陈特征，$\iota_\kappa$ 是把一个全纯指标换成反全纯指标的零次导子。每枚曲率只能被换一次。全部 $j!$ 个排列在上同调中相等，因所得各二次障碍彼此交换，抵消陈特征中的阶乘。

$B_0,B_1$ 的完整陈表相同，$B_0$ 可延拓，故两份的幂迹全零。$K_X$ 平凡，$B_1$ 稳定简单，Serre 对偶给出
$$
                  \operatorname{tr}:\operatorname{Ext}^{42}(B_1,B_1)
                                \longrightarrow H^{42}(\mathcal O_X)
$$
为同构，其对偶是标量到全部全纯端态的映射。因此二十一枚的乘积本身为零。这里的幂是同一 Ext 代数中的乘积，并不表示可以先延拓二十阶。相反，$B_1$ 在任一非零一次方向已不能延拓。
