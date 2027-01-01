# 从配对选择的交错和直接得到 Chow 恒等式。对每个域都保留整个零循环群

以下所有 Chow 对应取有理系数，复射影光滑模型上按从左向右的推前方式作用，复合照算子顺序。设 $R\to C$ 为连通平展双覆盖，换层为 $\sigma$，$C$ 属 $n+1$，$P=\operatorname{Prym}(R/C)$。取[第 137 份](./137-abelian-sign.zh.md)的 $d=n$ 及其 $V$，记换层为 $\tau$。本页证明的恒等式在有理等价下成立，并非只在有理上同调上成立。

## 1. 两条真正的对应

令
$$
 \epsilon=\tfrac12(\Delta_R-\Gamma_\sigma),\quad
 e=\tfrac1{n!}\sum_{\pi\in\mathfrak S_n}\Gamma_\pi\circ\epsilon^{\boxtimes n},
 \qquad p=\tfrac12(\Delta_V-\Gamma_\tau).
$$
这里 $e$ 在 $R^n$ 上，$p$ 在 $V$ 上，排列取正号。仅在上同调的一次位置上因 Koszul 规则出现外幂。第 137 份的有限映射 $q:R^n\to V$ 次数 $N=2^{n-1}n!$，且
$$
              q^*q_* =\sum_{g\in \ker(\mathrm{parity})\rtimes\mathfrak S_n}
                                     \Gamma_g,\qquad
                q^* p q_*=N e,\qquad q_* q^*=N\Delta_V .
$$
下标的核是 $n$ 个独立换层中偶次换层的群。因 $q$ 有限，纤维积的所有顶维分量由一般平展处决定，所以图等式在 Chow 中正确。

令 $a(x)=[x-\sigma x]\in J(R)$。这个像可能位于范数核的另一分量，故先取基点 $x_0\in R$，使用
$$
       a_0(x)=a(x)-a(x_0)\in P,\qquad
       F:R^n\to P,\quad F(x_1,\ldots,x_n)=\sum a_0(x_i).
$$
令 $\mathcal L$ 为 $J(R)\times R$ 的规范 Poincaré 线丛限到 $P\times R$，$\lambda=c_1(\mathcal L)$。在 $P\times R^n$ 取
$$
                G=\prod_{j=1}^n\lambda_{P,j}
$$
作为从 $P$ 到 $R^n$ 的对应。

## 2. 展开恰剩置换

有
$$
                  e\,G\,F_* e=2^n n!\,e .                         \tag{1}
$$
为证明这一点，将 $G$ 沿 $F\times1$ 拉回到 $R^n\times R^n$。Poincaré 线丛在参数加法下逐份相乘，由沿 $R$ 固定基点的归一化可知。因此每个目标位置 $j$ 的因子变成对源位置 $i$ 的求和。单项是 $(a_0\times1)^*\lambda$，其在 $R_i\times R_j$ 上为
$$
              \Delta_{ij}-\Gamma_{\sigma,ij}
                  +\operatorname{pr}_i^*D+\operatorname{pr}_j^*D'
$$
的类。确实两份图之差在第 $i$ 个点的纤维上给出该点减去换层点。常数平移 $-a(x_0)$ 用第二投影项修正。相同纤维类的两线丛之差再从第一因子拉回，得式。

展开 $n$ 个因子。若目标 $j$ 缺失，目标侧 $e$ 将它杀掉。若源 $i$ 缺失，源侧 $e$ 亦将它杀掉。每个因子至多含一个源位置和一个目标位置，所以必须每个因子都取两份图之差，且所选的源位置全不同。余下 $n!$ 种置换，每项为重排后的 $2^n\epsilon^{\boxtimes n}$。两边再乘 $e$ 就得到 (1)。上述消去逐项发生于实际循环类，不用任何关于同调等价与有理等价一致的假设。

## 3. 经一张阿贝尔簇分裂

记
$$
       U=F_*q^*p,\qquad L=\frac{1}{N\,2^n n!}\,p q_*G .
$$
则 $LU=p$。因为 $q^*p=e q^*p$，$p q_*=p q_*e$，代入 (1) 即得。因此
$$
                         \Pi=UL\in CH^n(P\times P)_\mathbb Q
$$
为实际幂等元。它的有理上同调像恰为 $H^n(P)$，由第 137 份及维数相等。此处不必从上同调等价推 Chow 等价，也无须指定它与某个已有的 Künneth 投影在 Chow 中相同。

以上所有恒等式在任意扩域后保持。特别地，$V$ 的换层反号零循环群与 $P$ 的 $\Pi$ 像在每个扩域上实际同构。
