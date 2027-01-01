# 维数一或二的非复乘简单因子与任意阿贝尔簇之间何时能耦合

[第 122 份](./122-grid-lattice.zh.md)给出的 K3 幂结论还需和环境阿贝尔曲面配合。以下单独给出所需的群论。有关低维群的具体表参看 [Moonen–Zarhin，§2.1–2.4](https://arxiv.org/pdf/math/9901113#page=8)。由不同来源先判断共同群因子，再把有共同表示的两份并回同一来源，这个思路也可比较 [rStation 第 200 份稿件](https://rstation.ai/problems/hodge_conjecture/papers/200)。

**命题。** 若 $A$ 为维数一或二的简单非复乘复阿贝尔簇、$B$ 任意复阿贝尔簇，则
$$
   \operatorname{Hom}(A,B)=0\quad\Longrightarrow\quad
    \operatorname{Hg}(A\times B)=\operatorname{Hg}(A)\times\operatorname{Hg}(B).
$$

令 $V=H^1(A,\mathbb Q),W=H^1(B,\mathbb Q)$，左作用一次或一次的对偶选择不影响下文。记联合连通 Hodge 群的有理李代数为 $\mathfrak g$，$A$ 对应的李代数为 $\mathfrak a$。它为有理简单，复化的各简单项为 $\mathfrak{sl}_2$ 或 $\mathfrak{sp}_4$。在实二次乘法情形有两份 $\mathfrak{sl}_2$。$V_\mathbb C$ 是它们各自标准表示的直和，允许重数。Hodge 圆的生成元除以 $i$ 后，记为 $H$，它在各标准项上的特征值为正负一。特别地，两份实二次嵌入都起作用。

若不是直积，则按约化李代数的分解，$\mathfrak g$ 中存在一份有理简单理想 $\mathfrak s$，投影到 $\mathfrak a$ 为同构，同时在 $W$ 上非零。否则两投影的满射性已经给出直积李代数。取其余有理理想的直和为 $\mathfrak r$，含中心。

在 $W_\mathbb C$ 取任一受到 $\mathfrak s$ 非平凡作用的不可约 $\mathfrak g_\mathbb C$ 成分，写成各简单项与中心的外张量。各简单项上，$H$ 的最大最小特征值差必须不超过二，因为总和只有正负一且外张量取各项独立的和。对 $\mathfrak{sl}_2$ 最高权 $a$，此差为 $2a$。对 $\mathfrak{sp}_4$ 取标准权坐标 $a\ge b\ge0$，$H$ 在 Weyl 共轭下为 $(1,1)$，故差为 $2(a+b)$。所以恰有一份 $\mathfrak s_\mathbb C$ 简单项在该成分上作用，且是标准表示。它已经给出正负一全部跨度，因而 $\mathfrak r$ 中的 $H$ 分量在该成分上作用为零。

于是
$$
          \operatorname{Hom}_{\mathfrak s}(V,W)\ne0 .
$$
这是有理线性方程组，复化后有非零解即足够。每份这样的交织都与整个 $H$ 交换，因 $\mathfrak r$ 的 $H$ 分量在 $V$ 以及上述每一份非平凡成分上均为零。故有非零有理 Hodge 态射。由复阿贝尔簇的一次 Hodge 对应和对偶极化，可得非零 $\operatorname{Hom}(A,B)$，矛盾。

这份证明只在非复乘的小因子的每个简单项都带有完整的正负一时适用。对环面必须另查联合字符。
