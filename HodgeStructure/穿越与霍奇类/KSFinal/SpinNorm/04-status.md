# 几何输入、推广范围与先行文献

## 1　区分原猜想、已有预印本和这份计算

* [rStation 讨论 7](https://rstation.ai/r/hodge_conjecture/posts/7)提出同一阶八二面体正规闭包中的三曲面缺口。[文 6 的命题 C 与定理 E](https://rstation.ai/problems/hodge_conjecture/papers/6)计算了例外空间，指出若只用由相应阿贝尔 CM 域产生的 Weil 类并沿指定操作传递，额外部分无法出现。[文 29](https://rstation.ai/problems/hodge_conjecture/papers/29)的乘积结论保留了限制同一正规闭包中三种类型共同出现的条件。这些都不能作为今天尚未解决的证据。
* [OpenAI 的 2026 年 10 月 6 日 CM 阿贝尔簇预印本](https://github.com/openai/math/tree/main/preprints/The-rational-Hodge-conjecture-for-CM-abelian-varieties-October-6-2026)明确给出所有 CM 阿贝尔簇及其乘积的有理与一般化霍奇结论。它还在[引言](https://raw.githubusercontent.com/openai/math/main/preprints/The-rational-Hodge-conjecture-for-CM-abelian-varieties-October-6-2026/build/sections/01-introduction.tex)解释 Hazama、Gao–Ullmo 的四标签关系及利用收缩实现一般平衡张量的既有思路。另有[已撤回的 K3 乘积稿](https://github.com/openai/math/blob/main/preprints/The-rational-Hodge-conjecture-for-products-of-K3-surfaces-October-4-2026/README.md)，两者状态不能混同。本组不将前述三曲面的 HC 或 GHC 当作首次结论。[van Hoften–Sempliner 的 10 月证明](https://hexagonmath.org/2610.00259v2)也直接论述一般 CM 情形。这些稿件均未作为证明输入。
* 本组的目的在于从固定四次几何读数直接取出例外张量，算清同一个乘积、同一个固定来源能做什么。包括显式迹型变换、一枚同态对全部四线的同时非消失、固定三或四曲面时精确的缩并拷贝数、杯积最小次数和去一层的来源缺口。没有据此声称一般有理霍奇猜想已经解决，也不主张穷尽了各项相关文献。

## 2　两个互不相需的几何输入

第一条路径只用本地[第 611 至 615 份](../../615-八维二次空间的两类半旋量在代数对应中相遇.md)到指定四次类的代数性为止。一次拉回的精确结论使用这个输入，且只在这里用到。对这部分依赖，几何论证仍属手证。仅希望从另一项已有几何构造拿到四线和[拷贝数结论](./03-cost.md)时，也可以如下做。

在 K3 格 $\mathbb U^3\perp E_8(-1)^2$ 的有理化中取两份双曲面，在一枚 $E_8(-1)_\mathbb Q=\langle-1\rangle^8$ 内取四条坐标负向，得到 $V_1$。用[第一份](./01-carrier.md)的等距搬入周期。没有非零有理 $(1,1)$ 向量，因为在域的一条嵌入上取值为零的域元只有零。由标记 K3 的周期满射得到曲面 $S$，整个有理正交补为 Néron–Severi 空间；其中有正平方有理向量，故 $S$ 可射影，且 $T_S=V_1$。

采用 [2026 年 9 月 30 日的 K3 二次轨迹预印本](https://raw.githubusercontent.com/openai/math/main/preprints/Algebraic-Kuga-Satake-correspondences-and-Hodge-conjectures-on-a-K3-quadratic-locus-September-30-2026/build/paper.tex) 的指定 Kuga–Satake 对应定理作外部手证输入。它给 $T_S\to W_0\otimes W_0$，$W_0=C^+(T_S)$ 为全偶代数的正则模，一次极化降指标前是 $v\mapsto(a\mapsto vaw)$，$q(w)\ne0$。把它在向量位置用 $T_S$ 的逆型自配对，给一份四位置代数张量。逆型由曲面对角类去掉零、四次和除子部分得到，逆极化和一次投影在阿贝尔簇上代数。

这里每个半旋量在 $W_0$ 中重数八。对任一向量权 $e$，$v_e\mapsto (a\mapsto v_eaw)$ 非零，且由左 Clifford 乘法，它在权差为 $e$ 的每一允许位置都有非零块。也可同[第二份](./02-witness.md)使用 Weyl 群传递性，极化的降指标在各对偶权空间间给可逆矩阵。取一份四线平衡组，将第一组与第二组各一枚配对，另两枚配对。两对的权相反，每对只选中唯一向量权，故收缩后相应四位置张量非零。各位置可分别用有理一次态射扩域后的线性组合投向目标，外乘四个互异标记即送到 $H^4(X)$。对有限个所需线的有理代数张成，避开每个系数为零的真子空间，得到一份共同的有理代数四次类。用该类替换 $f^*z$ 即可完成[第三份](./03-cost.md)全部结论。此路径没有证明它必是第 614 份原始四次类的一次拉回。

## 3　局部整体推广

令 $N'$ 为任意次数八的正规 CM 域，$F'$ 为实子域，$D>0$ 代表 $N'$ 的判别式平方类。用[极大环面嵌入判据，Bayer-Fluckiger 推论 3.1.2](https://arxiv.org/pdf/1305.3411#page=6)。域情形只含一个不可约项，实处为非分裂，满足该推论的前提。它表明
$$
      \operatorname{Tr}_{N'/\mathbb Q}(\lambda' x\bar x),
      \qquad\lambda'\in (F')^\times
$$
能实现为
$$
      V_D=H^2\perp\langle-1,-1,-1,-D\rangle
$$
当且仅当 $2$ 的上方至少有一处 $F'$ 素位在 $N'/F'$ 中不分裂。

验证如下。维数八的符号判别式无额外负号，两边判别式相同。实处要求一个正位置，满足签名条件。若素数 $p$ 的上方各处均分裂，则任一迹型局部双曲，故 $D$ 在当地为平方。$V_D$ 的后四维此时为负 Hamilton 范数型，在每个奇素处双曲，在二进处各向异性。因而判据中的全分裂处双曲性正好等价于所述二进条件。若需指定哪一对嵌入承载正号，可用 Galois 自同构移动。

对这样的 $N'$，选相应的 K3 型周期。在第 615 份中取平方为 $D$ 的正向 $w$，取 $V_D=w^\perp$。四个位置仍有十六个符号标记，半旋量按每个标记各出现两次。每个轨道一次的有理实现可取其稳定子固定域及相应 CM 型；稳定子不含复共轭，而复共轭居中，故确为 CM 域。令 $X_*$ 取各轨道对应简单簇各一份，总维数八。$Y\sim X_*^2$。在[第二份](./02-witness.md)中把 $h$ 换成 $w$，$\Omega$ 的补项成为 $P(w)\wedge P(w)/(2D)$，仍然没有贡献。同一证明给 $X_*$ 的一次共同拉回、拷贝数、杯积界和一般化霍奇结论。若 $N'$ 的群为阶八二面体，奇偶分组稳定，三曲面结论也照旧。若 $D$ 为平方，第二节的 K3 二次轨迹路径同样适用。只在给出的两条输入各自适用的范围内主张其结论。

特别对原例，不需要极大环面嵌入判据。也可旁证二进条件。$\mathbb Q_2(\sqrt2,\sqrt7)$ 为双二次扩张，分解群映满 $G/\langle c\rangle$。$D_4$ 的每个四元子群都含 $c$，故分解群只能是 $G$ 本身。
