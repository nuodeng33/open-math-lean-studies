# 不预先给出 Kuga–Satake 伙伴的混合检验

**手证推论，待复核。** 对本原二次空间 $V$ 秩二十一、$\operatorname{Hg}(V)=\operatorname{SO}(V)$ 的极化 K3 曲面，结合 [OpenAI 的联合 Hodge 群与权宽论证](https://raw.githubusercontent.com/openai/math/main/preprints/A-Conditional-Reduction-for-Algebraic-Kuga-Satake-Correspondences-September-10-2026/build/sections/generic.tex) 和[奇槽回取](EXTERNAL.md)，可以在下列两种场景中不预先指定阿贝尔伙伴。$a$ 是预先给定的任意正奇数，$a<21$。

* $b=2$ 或 $4$，$B$ 可为任意复阿贝尔簇。
* $b$ 是任意正偶数，$B$ 是一枚复简单阿贝尔簇。

若 $S^a\times B^b$ 上有一个有理代数类在 $V^{\otimes a}\otimes H^1(B,\mathbb Q)^{\otimes b}$ 上的投影非零，即可恢复指定的全偶 Kuga–Satake 对应。若直接在 $S^a\times B$ 上找到 $V^{\otimes a}\otimes H^b(B,\mathbb Q)$ 的非零投影，沿相加映射拉回 $B^b$ 再提取多次数 $(1,\ldots,1)$ 也符合前提。$b=2,4$ 时最后的 $b$ 个因子也可为不同阿贝尔簇或不同曲线。曲线的一次部分可经 Jacobian 替代，使用有理代数对应。

## 1. 使用已有的权宽论证

设 $U=H^1(B,\mathbb Q)$、$W=C^+(V)$。按上述已引论证，联合有理 Hodge Lie 代数分成 $\mathfrak g\oplus\mathfrak h'$。其中 $\mathfrak g\simeq\mathfrak{so}_{21}$ 映到第一侧；$\mathfrak h'$ 在 $V,W$ 上平凡。有理分解
$$
                         U=U_s\oplus U_0,\qquad
 U_0=U^{\mathfrak g},\quad U_s=\mathfrak g U
$$
是 Hodge 分解。$U_s$ 复化后是若干份同一旋量模。具体地，Hodge 圆无穷小作用在 $V$ 上的权为 $2,0,-2$，在一次槽上只有 $1,-1$。在每个不可约 $\mathfrak g_\mathbb C$ 模上最高权首坐标 $\lambda_1$ 给出的极差 $4\lambda_1$ 至多为二。故非平凡部分只有旋量，且圆作用在 $\mathfrak h'$ 方向的分量 $D'$ 在此为零。所有有理 $\mathfrak g$ 模映射 $U_s\to W$ 交织 Hodge 圆，且其复张成是全部复模映射。上述投影及这些映射都由有理阿贝尔同态实现。

## 2. 分解任何给出的非零输入

选出原张量 $q$ 在 $U_s,U_0$ 各槽投影中的一份非零分量 $q'$，记其中 $U_s$ 槽数为 $t$。它被 $\mathfrak g$ 保持。$t=0$ 时奇数个 $V$ 槽会单独不变，而 $a<21$，不可能。旋群中心的 $-1$ 在 $V,U_0$ 上平凡，在 $U_s$ 上为负，故 $t$ 为偶数且至少为二。

若 $B$ 简单，$U_s\ne0$ 推出 $U_s=U$。一般 $B$ 且 $b=2,4$ 时，仅多出 $b=4,t=2$ 这一种情况。此时选定的非零分量还带两个 $U_0$ 槽。$D'$ 杀死该张量，且只作用于这两个槽。取其余有理张量空间任意坐标，得到的 $U_0^{\otimes2}$ 系数均为有理 $(1,1)$ 类，因为 $D'$ 在 $U_0$ 上恰好就是 Hodge 圆的无穷小作用。在 $B^2$ 上这些系数均代数。取其中一枚非零者，借助极化作对偶缩并，可使剩余张量非零。这里取坐标只用于证明某个对偶缩并可行，实际使用的缩并本身是代数的。

之后只有 $V$ 和 $U_s$ 槽。逐个 $U_s$ 槽可选有理 $\mathfrak g$ 模映射到 $W$，使最后张量仍非零。这是因为这些映射的共同核为零，故其有限组的直和为单射，各直和的张量积仍单射。选一份非零分量，便得[奇槽回取](EXTERNAL.md)所需的真正混合代数张量。

## 3. 范围

已有条件归约覆盖 $a=1,b=2$，并处理其很一般输入在整个极化分支上的特化。本页使用其权宽判据，增加的问题是如何取回任意奇数个外部槽以及额外的阿贝尔槽。没有把此前已处理的特例作为新结论。任意 $B$ 与 $b\ge6$ 的组合可能还留下四个以上的 $U_0$ 槽，现有论证不能保证其有理 Hodge 系数已经代数。

本页仍要求第一份代数投影非零。Hodge 模中出现此型、某个反射轨道稠密、一个特殊周期上有分解，这些信息本身都没有提供所需输入。
