# 任意原簇乘很一般曲面，完全整分解与固定维数的例子

设 $X$ 为任意光滑连通复射影簇，$S\subset\mathbb P^3$ 是相对 $X$ 很一般的 $d\ge4$ 次曲面。记
$$
         h=c_1(\mathcal O_S(1)),\qquad
         R=d(d^2-4d+6)-3.
$$
则 $R=b_2(S)-1$，可由切丛总陈类 $(1+h)^4/(1+dh)$ 与 $H^1=H^3=0$ 直接算出。取任一整补 $H^2(S,\mathbb Z)=\mathbb Z h\oplus T$，$\operatorname{rank} T=R$。补空间不要求正交。

## 1　全部系数与全部支撑层

由[第 85 份](./85-hypersurface-grid.zh.md)，对任意系数 $A$，
$$
\begin{aligned}
 N^r H^k(X\times S,A)
 ={}&N^r H^k(X,A)\boxtimes 1\\
  &\oplus N^{r-1}H^{k-2}(X,A)\boxtimes h\\
  &\oplus N^r H^{k-2}(X,A)\otimes T\\
  &\oplus N^{r-2}H^{k-4}(X,A)\boxtimes[\mathrm{pt}].
\end{aligned}                                                      \tag{1}
$$
这同时确定整代数像和整霍奇类模代数类的全部差距。用[第 80 份](./80-curve-integral.zh.md)的记号，省略第二因子的固定基向量，有
$$
\begin{aligned}
  \mathcal A^p(X\times S)
    &\simeq\mathcal A^p(X)\oplus\mathcal A^{p-1}(X)
                                    \oplus\mathcal A^{p-2}(X),\\
  \mathcal Z^p(X\times S)
    &\simeq\mathcal Z^p(X)\oplus\mathcal Z^{p-1}(X)
          \oplus\mathcal Z^{p-2}(X)
          \oplus H^{2p-2}(X,\mathbb Z)_{\rm tors}^{\oplus R}.        \tag{2}
\end{aligned}
$$
由于 $h$ 存在整补而 $h^2=d$，这里把正交的本原格直接当成整补会在 $d$ 的素因子处产生问题。式 (1) 只需 $W^\vee$ 的一份整截面。

## 2　有任意有限群输入的四维例子

任意光滑连通复射影曲面 $X$ 的所有整霍奇类都已代数。因此 $X\times S$ 的全部整霍奇缺口仅可能在余维二，且
$$
               \mathcal Z^2(X\times S)
                    \simeq H^2(X,\mathbb Z)_{\rm tors}^{\oplus R}.
$$
给定任意有限阿贝尔群 $G$，用 Godeaux–Serre 构造取 $\pi_1(X)=G$，于是 $H^2(X,\mathbb Z)_{\rm tors}\simeq G^\vee\simeq G$。例如取足够多份复正则表示直和，使每个非单位元的任一射影固定分量余维至少三。在射影商中以一般很丰沛超平面切成避开所有这些像的曲面。上方是自由覆盖和光滑完全交，单连通性由整 Lefschetz 得到，故商的基本群为 $G$。这样在固定维数四、固定余维二取得恰为 $G^{\oplus R}$ 的整个整缺口。$d=4$ 给 $R=21$，且所取第二因子是一张很一般四次 K3。增大 $d$ 后重数无界。

## 3　单连通六维例子的全部挠输入

用[第 76 份第 3 节](./76-bockstein-threefold.zh.md)的加权构造，得到单连通 $V^5$，再取充分高次很一般光滑截面 $X^4$。$H^4(X,\mathbb Z)_{\rm tors}\simeq G$，全部来自 $V$ 的实际整除子乘积。$H^2(X)$、$H^6(X)$ 无挠，因为单连通、$H^3(X)=0$ 及 Poincaré 对偶。这里若只算这些陈述，第一次普通切片不必很高次。

对 $X\times S$，用 (1) 可直接得到
$$
 \frac{H^6(X\times S,\mathbb Z)_{\rm tors}}
      {H^6(X\times S,\mathbb Z)_{\rm tors}\cap\mathcal A^3(X\times S)}
                      \simeq G^{\oplus R}.                          \tag{3}
$$
两因子均单连通。公式 (3) 的分子只取整上同调的挠子群，不能把它替换为全部整霍奇缺口。完整缺口仍应按 (2) 把 $X$ 自身各项加上。

若同时取 $X$ 充分高次很一般，$H^4(X,\mathbb Q)$ 的有理霍奇类全部来自 $V$。可由有理霍奇轨迹、光滑射影族全局不变圈定理和 [Nori 连通性](https://arxiv.org/pdf/math/0403150#page=1)得到。具体对一份持久的有理霍奇向量，极化定号性给有限单值轨道，有限 étale 换底后为平坦不变量，可取总类。Nori 在该光滑参数底上给总类来自 $V$ 与参数的乘积，限制到纤维即得。$V$ 的这些方向有实际代数代表。其余偶次由弱 Lefschetz、除子定理和硬 Lefschetz 即知。故此时 $X\times S$ 满足全部有理霍奇猜想，同时 (3) 的群随 $d$ 增长。这组例子精确区分了有限系数的隐藏方向与未解决的有理存在性。
