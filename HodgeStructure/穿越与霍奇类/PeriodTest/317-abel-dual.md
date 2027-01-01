# 317　互补外幂在整张 Jacobian 上互为反射对偶

沿 [312](./312-abel-point.md)。$A$ 不必自对偶，$K_l$ 是沿 $\alpha_l$ 的交替直像，$K_r$ 为支撑在 $\kappa$ 的一维点层。写
$$
   \epsilon:\operatorname{Pic}^{r-l}(B)\longrightarrow
                    \operatorname{Pic}^{l}(B),\qquad
   L\longmapsto\kappa\otimes L^{-1}.
$$
则在有理可构造导出范畴中有
$$
                      K_{r-l}\simeq\epsilon^*\mathbb D K_l,          \tag{1}
$$
其中 $\mathbb D$ 为 Verdier 对偶。特别当 $A$ 为自对偶的交复形时，忽略 Tate 扭转有 $K_{r-l}\simeq\epsilon^*K_l$。这是整份层上的结论，因此同时控制每个开部，而非仅比较全局维数。

## 一　构造箭头

由两组分别交替后取全交替，得到卷积态射
$$
                        K_{r-l}*K_l\longrightarrow K_r .
$$
固定 $K_r\simeq\mathbb Q_{\{\kappa\}}$ 的一个非零标定。张量积映射 $m:\operatorname{Pic}^{r-l}\times\operatorname{Pic}^l\to\operatorname{Pic}^r$ 在 $\kappa$ 上的纤维正是 $\epsilon$ 的图。由点嵌入的 $i^*$ 与 $i_*$ 伴随及适当换底，上述配对等价于
$$
      R\Gamma(\operatorname{Pic}^{r-l},K_{r-l}\otimes\epsilon^*K_l)
                                \longrightarrow\mathbb Q.
$$
底是适当的，故按 Verdier 对偶给出 (1) 左端到右端的箭头。这一步没有假定任何张量商范畴刚性。

## 二　任何秩一扭曲上都是完全配对

沿 312 用基点平移到同一 Jacobian。取其上任何秩一复局部系统 $\lambda$。在图上，第二份 $\lambda$ 经 $\epsilon$ 拉回等于第一份 $\lambda^\vee$ 乘 $\lambda_\kappa$ 这一常值线。故将上述箭头扭 $\lambda$ 后取全局，上述配对正成为
$$
       H^0(K_{r-l}\otimes\lambda)
                  \otimes H^0(K_l\otimes\lambda)
                                  \longrightarrow\lambda_\kappa .
$$
确切地说，先取两份上同调的外积再限至图，就是第一节的点上取茎。因而它也正是在卷积配对上应用 $R\Gamma(-\otimes\lambda)$，利用 $m^*\lambda=\lambda\boxtimes\lambda$ 所得。由 312 第一节，这就是 $r$ 维空间上互补次数的楔积配对，故完美，且其它全局次数均为零。

所构造态射的锥于是扭任何秩一局部系统后上同调全消。仍用 [Schnell，定理 7.4](https://www.math.stonybrook.edu/~cschnell/pdf/papers/holonomic.pdf#page=9)，这个锥及它的所有移位都得是反常层，故必为零。这证明 (1)。若 $A$ 自对偶，则适当直像与外积保持对偶，置换的符号投影与其转置相同，所以 $\mathbb D K_l\simeq K_l$。

这里选取的标定只影响非零倍数。实际的有理箭头由有限投影和有理点层的标定给出，证明是同构才借用复化。
