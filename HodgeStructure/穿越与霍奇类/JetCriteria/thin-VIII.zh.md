# 稀薄余维独审（八）奇微分的调和部分和降次读数。两个阈值都可只看代数类维数

手证。沿主册 1516–1523 与 [七](./thin-VII.zh.md)。不假设奇偶投影。记 $a_{n,p}$ 为 $X^n$ 余维 $p$ 的实际代数类像维数。若 $B(X)$ 失败，则存在与 $X$ 和固定极化有关的 $c>0$ 使
\[
 \boxed{\quad \frac{b_{n,p}}{h_{n,p}}\ll_X e^{-c nt^{d-1}},\qquad
        \frac{a_{n,p}}{h_{n,p}}\ll_X e^{-c nt^{d-1}}+t.\quad}        \tag{1}
\]
这里 $p\to\infty,\ p=o(n)$，$tF'(t)/F(t)=2p/n$。特别主册 1516 两档尺度的阈值结论均可只要求相应位置的循环在**同调上独立**，不必另给互补端或估算数值等价。

## 一、奇微分只能向较高次数移动

若第七页第一种分支成立，直接用 [六](./thin-VI.zh.md) 即足，那里的计数不使用奇偶投影。否则取第七页的奇微分 $D$，位移 $\ell>0$。在 $V$ 上用主册 925 为霍奇紧群 $H$ 选择的分次正定 Hermitian 内积；不要求它与第七页的辅助内积相同。记伴随为 $D^*$。

记 $j_0$ 为 $D$ 非零作用的最低输入次数。$D$ 与所有已知的低次纯投影交换，故 $j_0\ge i$。由 $D$ 无穷小保持 $Q$，在 $j\to j+\ell$ 非零必也在 $2d-j-\ell\to 2d-j$ 非零，所以 $j_0\le d-1$。设
\[
                   V^\flat=\ker D\cap\ker D^*.
\]
这是分次子空间。它在 $j<j_0$ 次不损失任何维数，在 $j_0$ 次至少少一维。

在 $V^{\otimes n}$ 记 $D$ 逐位置求和的作用为 $\partial$，在第 $i$ 槽前插入前 $i-1$ 槽总次数的奇偶号。伴随 $\partial^*$ 就是同样方式使用 $D^*$。不同槽上奇算子交替，因而 $\partial^2=0$ 且
\[
 \partial\partial^*+\partial^*\partial
     =\sum_{j=1}^n(DD^*+D^*D)_j,\qquad
 \ker\partial\cap\ker\partial^*=(V^\flat)^{\otimes n}.
\]
最后用各槽半正算子的核。有限维正交分解给
\[
          \ker\partial=\operatorname{im}\partial\ \perp\
                                           (V^\flat)^{\otimes n}.
\]
所有代数类均在 $\ker\partial$，互补代数类也是。几何交型为各槽超配对的张量积，自带 Koszul 号，所以 $\operatorname{im}\partial$ 与 $\ker\partial$ 正交（对交型而言）。故 $b_{n,p}$ 不超过总次 $2p$ 的霍奇类到调和部分的正交投影秩。

## 二、投影不与 $H$ 交换也能保住指数

写 $L=\bigoplus_{j<j_0}V_j$，$M=\bigoplus_{j\ge j_0}V_j$，$M^\flat=M\cap V^\flat$，分次维数多项式分别记为 $F_L,F_M,F_{M^\flat}$。给定 $r$ 份高槽，记
\[
            R_r=\operatorname{span}_\mathbf C
                    \{g^{\otimes r}(M^\flat)^{\otimes r}:g\in H\}
                                \subset M^{\otimes r}.
\]
从霍奇类到调和部分的投影先通过到 $L^{\otimes(n-r)}\otimes R_r$ 的正交投影，后者保持 $H$ 不变性。由于 $g^{\otimes r}$ 的条目只用固定个数的矩阵变量、总次 $r$ 的单项式，有
\[
 \sum_a t^a\dim R_r^a
       \le \binom{r+b^2-1}{b^2-1} F_{M^\flat}(t)^r
       \le C_\epsilon ((1+\epsilon)F_{M^\flat}(t))^r,
                  \qquad b=\dim V .
\]
确切地，将整个算子矩阵按这些单项式展开，每份系数矩阵对 $(M^\flat)^{\otimes r}$ 的每一总次数的像维数不超过那一次的源维数；也可直接限制到分次保持矩阵。如此只在 $r$ 枚高槽上付多项式代价。

固定充分小的 $\epsilon>0$，便有对小 $t$
\[
        F_L(t)+(1+\epsilon)F_{M^\flat}(t)\le F(t)-\tfrac12 t^{j_0}.
\]
现在将第六页第一节中 $R(t)$ 换成 $(1+\epsilon)F_{M^\flat}(t)$，计数前只多一个固定因子 $C_\epsilon$。其第二节原样适用：只要 $nt^{j_0}\to\infty$，只在 $n-r$ 份低槽上取绝对值积分，低次外的体积损失至多 $(nt^{j_0})^{(\dim H+1)/2}$，$r>n/2$ 的尾项直接取绝对值。故调和投影秩与 $h_{n,p}$ 的比至多 $O_X(e^{-c nt^{j_0}})$，有界尺度则用一。得 (1) 第一式。

## 三、真正的代数维数只再损失一项

把 $D^*$ 放进 $H$ 的固定有限维表示
\[
                    U=\bigoplus_j\operatorname{Hom}
                                     (V_j,V_{j-\ell})
\]
中，零位置略去。对每个 $H$ 不变的次数 $2p$ 张量 $x$，对应的映射
\[
                 U\to (V^{\otimes n})^{2p-\ell},
                \qquad B\longmapsto \partial_B x
\]
为 $H$ 交织，$\partial_B$ 仍用奇符号逐槽施加。因为 $H$ 保持所有次数与奇偶。取 $x$ 来自代数类，若该映射为零，则 $\partial^*x=0$，所以 $x$ 属于上述调和部分。故 $a_{n,p}$ 最多是在第二节已估计的维数外再加上一份
\[
                  \dim\operatorname{Hom}_H
                        (U,(V^{\otimes n})^{2p-\ell}).
\]

对后式按主册 1519 的原参数取傅里叶系数，额外的 $U^\vee$ 迹绝对值至多 $\dim U$。得上界
\[
            \frac{F(t)^n}{t^{2p-\ell}}\dim U
                \int_{H\times S^1}|f_t|^n
             \ll_X \frac{F(t)^n}{t^{2p}}t^\ell v_n(H)
             \ll_X t^\ell h_{n,p}.
\]
和主册 1520 一样先在选好发散次数与有界尾部极限的子列上做，两式的大常数结论再由反证抽子列得到。由 $\ell\ge1$ 得 (1) 第二式。

## 四、对原题的作用

在主册 1516 两个尺度上 $nt^{d-1}\to\infty$。若 $B(X)$ 失败，(1) 给 $a_{n,p}/h_{n,p}\to0$；若 $B(X)$ 成立，按主册 924 的极化论证 $a_{n,p}=b_{n,p}$。因此 1516 两个阈值结论都允许从互补交数表改为**仅给低余维一侧的有理循环，并测量同调独立性**。没有要求这些循环可联合铺展，也未证明一般簇上相应多的循环总能找到。
