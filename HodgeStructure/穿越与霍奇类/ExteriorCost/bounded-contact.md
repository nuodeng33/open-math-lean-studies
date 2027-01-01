# 有界丛族不能逼近倒数秩界，且首个超出代数张成的读数由有限除子精确决定

**工作手证。** 沿主册 1331，$X$ 光滑连通复射影，$p\ge1$，记
$$
    H=H^p(X,\Omega_X^p)/A^p_\mathbb C(X),\qquad
    \bar C(P,N)=\operatorname{Tr}(N\operatorname{At}_X(P)^p)/p!
                                         \pmod{A^p_\mathbb C(X)} .
$$
这里 $P$ 是 $X\times\operatorname{Spec}\mathbb C[t]/t^m$ 上**秩 $d$** 的丛，$N$ 是任意全局自同态，$m\ge2$。独立方向 rank-slope-I、II 的手证给出
$$
              [t^j]\bar C(P,N)\ne0\quad\Longrightarrow\quad dj>m .   \tag{1}
$$
以下只要限制在同一组有界底丛内，(1) 即可加强为**斜率严格增加**，并有准确的有限几何求值公式。不在此页重证 (1)。

## 1　结论

固定极化、秩 $d\ge2$、Hilbert 多项式及一个高扭数 $h$。考虑 $P/tP$ 高扭 $h$ 后全生成、没有正次上同调的全部丛，容许任意有限厚度、任意全局自同态。任选有限个这样的范围的并也可以。对每个 $m,j$，$0<j<m$，取
$$
      S_{m,j}=\operatorname{span}_{\mathbb C}
          \{[t^j]\bar C(P,N):\text{以上丛与自同态}\}\subseteq H .
$$
若要求 $N$ 幂零，每个系数的实际取值集合仍完全一样。存在有限多个正整数 $u_i$、线性子空间 $F_{i,k}\subseteq H$（$1\le k<u_i$，允许为零），与厚度无关，使得

1. 对一切 $m,j$，
$$
         S_{m,j}\subseteq
                       \sum_{i,\ k/u_i\le j/m} F_{i,k}.             \tag{2}
$$
若 $m$ 是全部 $u_i$ 的公倍数，(2) 对**同一厚度的每个 $j$** 都为等号。
2. 只要 $F_{i,k}\ne0$ 就有 $dk>u_i$。若存在非零输入，则全部可能首项比例的实际最小值为
$$
       \boxed{\quad
       \alpha=\min_{\substack{i,\ 1\le k<u_i\\F_{i,k}\ne0}}k/u_i
             \ \ge\ \frac1d+\frac1{d\max_i u_i}.
         \quad}                                                     \tag{3}
$$
它在某个有限厚度用一份丛、一枚幂零算子取到。若候选集为空，所有厚度的全部系数均在复代数张成内。

3. 对任一固定有界的约化丛族，有统一的正增量 $\varepsilon$，使 $j/m<1/d+\varepsilon$ 的系数全部在复代数张成内。此处允许该族只是一份有限型族的任意子集，取等结论则针对上方全部框架。

**直接几何推论。** 设固定 $X$、极化、秩 $d$ 和一个 Hilbert 多项式。一列超出复代数张成的系数若 $j/m\to 1/d$，则
$$
               \mu_{\max}(P/tP)\longrightarrow+\infty .
$$
事实上 [Huybrechts–Lehn 定理 3.3.7](https://ncatlab.org/nlab/files/HuybrechtsLehn.pdf#page=82) 说明固定 Hilbert 多项式及最大斜率上界的纯层有界，可统一取 $h$。每条斜率有界的子列都会与 (3) 矛盾。满维丛的两种斜率归一相差固定的正仿射变换。特别当约化整 $K_0$ 类为秩时，固定 Hilbert 多项式自动成立。

## 2　真实自同态给出参数上的正则函数

取高扭 $h$ 的商框架，记 $W$ 为相应维数的复空间。取
$$
 W\otimes\mathcal O_X(-h)\twoheadrightarrow\mathcal U
$$
的 Quot 中商为丛、正次上同调消失且 $W$ 给高扭全部截面基的开部 $R$。有自同态的参数概形 $Z$ 是 $R\times\operatorname{End}(W)$ 中矩阵保持核的闭子概形。具体用核及商的统一高扭，把核截面沿矩阵投到商的结果定为零，正次消失和生成保证与换底相容。也可用 $\mathrm{GL}(W)$ 对 $R$ 的无穷小作用置零。这些方程在矩阵变量中齐次一次。

任一所取的有限层表示都来自 $Z$ 上的弧，因高扭上同调消失、生成及截面基可在 Artin 局部底上提升。反向按普遍商取回即可。这里只用底丛的有界性，不对矩阵的幂零指数或所有高阶形变的族另加有界假设。

对 $Z$ 的每张仿射图，普遍商的相对 Atiyah 类只沿 $X$ 微分。取迹再投到 $H$，得到一枚 $H$ 值正则函数 $f$。因为 $X$ 固定，沿仿射底的所需群为 $H^p(X,\Omega_X^p)$ 张坐标环，取回与任意 Artin 弧相容。用一个 $X$ 方向的有限覆盖及普通 Čech 复形可直接验证。任一闭点上 $f$ 为零，因广义特征子丛的普通插入迹是其陈特征的加权和。

最后，在 $\mathbb C[t]/t^m$ 上可按 $N$ 的不同常数特征值分解。取特征值 $\lambda$ 的块减去 $\lambda$ 乘恒等，该块变为幂零，读数只减去普通常系数的 $\lambda\mathrm{ch}_p$。这里用主册 1332 的普通陈特征沿厚度恒定。故所有正次读数不变，甚至在模 $A^p_\mathbb C$ 之前已经不变。

## 3　只解消定义理想，不必对每个读数各作一次

选 $Z$ 的有限仿射覆盖，将各图嵌入光滑仿射空间。记定义理想为 $I$，把 $f$ 任意提升为环境多项式向量 $\tilde f$。若 $I=0$，则 $f$ 恒零；空图也略去。由 [Włodarczyk 定理 1.0.1](https://www.math.purdue.edu/~wlodarcz/singularities/Resolution.pdf#page=3)，对该理想取主理想化
$$
 \pi:\widetilde B\longrightarrow B,\qquad
         I\mathcal O_{\widetilde B}=\mathcal O_{\widetilde B}
                                         \left(-\sum_i u_i E_i\right)
$$
使右侧支撑为简单正规交叉。所有 $u_i$ 均为正整数。因 $f$ 在真实闭点处为零，$\pi^*\tilde f$ 在每个 $E_i$ 上至少消失一次。对 $\lambda\in H^\vee$ 写
$$
              v_i(\lambda)=\operatorname{ord}_{E_i}
                            (\pi^*(\lambda\tilde f)).
$$
恒零计为无穷。对 $1\le k<u_i$ 定义
$$
           F_{i,k}=\big\{\lambda:v_i(\lambda)>k\big\}^{\perp}.
$$
花括号是一份线性子空间。因两次提升之差来自 $I$，定义不依赖提升。只需有限次坐标及有限维线性代数，最后将所有图的表合起来。

这里有更具体的识别。取 $E_i$ 不遇其它分量的一般开部上的光滑点，在解消空间取过该点的横截弧，映回 $B$。它对 $I$ 的阶恰 $u_i$，故模 $t^{u_i}$ 后给出 $Z$ 的弧。$F_{i,k}$ 恰为上述弧的 $1$ 至 $k$ 阶读数的张成。只需比较零化子。如果 $v_i(\lambda)>k$，则所有这些读数均被 $\lambda$ 杀掉。如果 $v_i(\lambda)\le k$，在一般点取横截弧，首个非零的标量项正好具有该阶数。可以用局部正则参数的形式幂级数给出这些弧。由有限维性，固定一张有限横截弧的表已够同时取得所有 $F_{i,k}$。据此由 (1) 得 $F_{i,k}\ne0\Rightarrow dk>u_i$。

## 4　任意接触路径都在同一表内

给定一个厚度 $m$ 的弧，先在环境 $B$ 上提升到形式弧，可任改 $t^m$ 以后的项使泛点不在 $\pi$ 的非同构闭集及 $V(I)$ 内。确实对一份截断多项式坐标加 $t^m$ 乘一般常向量，只需避开有限个非零多项式恒等消失的条件。由适当性，弧提到 $\widetilde B$。记与各 $E_i$ 的接触阶为 $b_i\ge0$，则
$$
                      \sum_i b_i u_i\ge m .
$$
对于零化 (2) 右边的 $\lambda$，有 $v_i(\lambda)>j u_i/m$ 对每个 $i$。按局部正规交叉参数同时提出这些因子，得
$$
       \operatorname{ord}_t(\lambda \tilde f)
               \ \ge\ \sum_{b_i>0}b_i v_i(\lambda)
               \ >\ \frac{j}{m}\sum_i b_i u_i\ \ge\ j.
$$
从而 $\lambda$ 零化 $S_{m,j}$，得到 (2)。

若 $m$ 是公倍数，取第 3 节中每条横截弧，把原变量换为 $t^{m/u_i}$。原来 $k'\le k$ 的项落在 $(m/u_i)k'\le j$，再将自同态乘以 $t^{j-(m/u_i)k'}$ 即可在第 $j$ 项读出它。故 (2) 此时等号成立。这里可以在开始就用幂零自同态，每个产生的向量均由真正的丛和箭头给出。由此亦知 (3) 的最小值可在厚度为某个 $u_i$ 时取到。达到最低比例时该向量的更低次读数在 $H$ 中必为零。

对固定厚度，若记首次可能出现非零项的指标为 $j(m)$，完全没有时记作 $m$，有
$$
                \alpha m\le j(m)\le
                         \min\{m,\,k\lceil m/u_i\rceil\}
$$
其中 $(i,k)$ 为 (3) 的任一取等者。右边只需把同一弧变量换成 $t^{\lceil m/u_i\rceil}$ 后截断。由此不仅有斜率极限，对应的下界常数也是实际可达的。

## 5　独立于具体算子的正面取回

上述端点检验只需 $Z$ 的图和定义理想。若仅要判断给定厚度在 (3) 的禁止范围，甚至无需计算未知的代数子空间 $A^p_\mathbb C(X)$。对每个 $i$，取横截弧在以下各阶的读数
$$
                         1\le k\le \lfloor u_i/d\rfloor .
$$
它们均有独立方向 rank-slope-I、II 上的实际循环取回。取其中一张有限表，张满所有这些读数在 $H^p(X,\Omega_X^p)$ 中的空间。再加上 $Z$ 的全部闭点读数的一组基，后者也是实际广义特征子丛的普通陈特征加权和。记此有限代数张成为 $A_0$。将第 3、4 节全过程的分母空间换成 $A_0$，以原自同态而不作幂零化，仍然成立。于是
$$
         \frac jm < \min_i \frac{\lfloor u_i/d\rfloor+1}{u_i}
           \quad\Longrightarrow\quad
                    [t^j]C_p(P,N)\in A_0 .                         \tag{4}
$$
若所有图均无相关除子，则只需闭点表。这里每份读数从有限张真循环得到，贝蒂有理时再求有理系数即可。该结论不从无界范围中自动给出一张统一表，未证明一般有理霍奇输入都拥有满足 (4) 的表示。
