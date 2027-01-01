# 椭圆辅助曲线（二十三）第二次用乘子理想，去掉环境维数代价

**工作手证，待复核。** [XV](./elliptic-XV.zh.md) 的引理允许环境射影维数固定。以下改为在**任意**光滑连通射影簇 $Y$ 内部工作。写 $\dim Y=n\ge1$，$L$ 很丰沛，要求 $L-K_Y$ 全局生成。对任一不可约约化闭子簇记 $\Delta_V=\int_V L^{\dim V}$。若 $d\ge1$ 为实数，且对所有 $Y\supseteq W\supsetneq V$ 有
$$
                      \Delta_V\le d^{\dim W-\dim V}\Delta_W,         \tag{1}
$$
则有整数 $t\le C_n d$，及一批 $L^t$ 截面，沿 $V$ 消失且在一般点的微分张满余法空间。$C_n$ 与 $h^0(L)$、$L^n$ 和 $Y$ 的其他资料都无关。

## 一　泛点与孤立截点分别处理

设 $W$ 是有限枚 $\le b$ 倍 $L$ 截面的公共零集的不可约分量，$b\ge1$。允许 $W=Y$ 对应空方程。设 $l=\dim W$。令
$$
           H_W(t)=\dim\operatorname{im}
                        (H^0(Y,L^t)\to H^0(W,L^t|_W)).
$$
以下证明，取 $T=nb+n+2,\ U=nT+2$，有

1. $H^0(Y,L^T)$ 中沿 $W$ 消失的截面的微分在一般点张满余法空间。
2. 对所有 $t\ge U$ 有
$$
                        H_W(t)\ge\Delta_W\binom{t-U+l}{l}.           \tag{2}
$$

第一条在 $W=Y$ 时为空。否则记 $\mathcal I$ 为所给方程生成的理想层，$\mathcal I\otimes L^b$ 全局生成。照 XV 第一节，在 $W$ 泛点取临界乘子理想 $\mathcal J(\mathcal I^\alpha)$，使 $0<\alpha\le n$ 且它在该泛点与约化理想相同。这里环境光滑就够，确实只须从对数解消中取中心为 $W$ 的各份 $(k_D+1)/a_D$ 的最小值。

对 $1\le i\le n$，
$$
            (T-i)L-K_Y-\alpha bL
                            =(L-K_Y)+(T-i-1-\alpha b)L
$$
丰沛。由 [Nadel 消失](https://www-fourier.ujf-grenoble.fr/~demailly/manuscripts/subaddmult.pdf#page=6) 和 Castelnuovo–Mumford 正则性，$\mathcal J(\mathcal I^\alpha)\otimes L^T$ 全局生成。故得第一条。

现在用一般的 $l$ 枚 $L$ 截面切 $W$，得 $\Delta_W$ 个不同点，均位于 $W$ 的光滑开部及上述梯度满秩开部。取 $\mathcal B$ 为这 $l$ 枚和第一条中的全部截面在 $Y$ 上生成的理想。各点处由梯度满秩及横截，$\mathcal B$ 就是相应的极大理想。**不要求**零集的其它部分也为有限点。

用第二份乘子理想 $\mathcal J(\mathcal B^n)$。它在每个上述点的局部仍为极大理想，由光滑点吹起的相对典范系数 $n-1$ 得到。因此这些点都是它的零概形的孤立约化分量。又 $\mathcal B\otimes L^T$ 全局生成，对 $t\ge U$，
$$
                    tL-K_Y-nTL=(L-K_Y)+(t-1-nT)L
$$
丰沛。故再次用 Nadel 消失，$H^0(Y,L^t)$ 满到该零概形上 $L^t$ 的全部截面，特别满到上述 $\Delta_W$ 点。即使还有正维部分，这些孤立点也是开闭子集，仍然可独立指定。

在到达末层之前，记每一层的约化截面为 $W'$，下一层为 $W''$。乘下一枚截面在 $H_{W'}$ 的限制像上是单射，其像进入限制到 $W''$ 的核，而这最后一份限制按定义满到 $H_{W''}$ 的限制像。于是
$$
                        H_{W'}(t)-H_{W'}(t-1)\ge H_{W''}(t).
$$
从末层的 $\Delta_W$ 个点由 $t=U$ 起逐次累加，给 (2)。

## 二　容器逐维下降

令 $j=\dim V$，从 $Y$ 和空方程（$b=1$）出发。若 $V$ 还不是一枚分量，对包含 $V$ 的每个分量 $W$，取同一份次数
$$
                     t=\lceil C(n)\max(b,d)\rceil
$$
且 $C(n)$ 足够大。由 (1)、(2) 和 [IX 式 (4)](./elliptic-IX.zh.md)，有
$$
       H_W(t)\ge\Delta_W\binom{t-U+l}{l}
                  >\Delta_V\binom{t+j}{j}\ge H_V(t).
$$
这里 $l>j$，$U\le C'(n)b$，故一个常数足够。逐分量加入一枚消去 $V$ 而不消去 $W$ 的 $L^t$ 截面。令 $b=t$ 继续，包含 $V$ 的分量最大维数严格下降，至多 $n$ 轮即得 $V$ 为分量。再用第一节首条，得所求的一般点余法方程。最后的次数仍为 $O_n(d)$。
