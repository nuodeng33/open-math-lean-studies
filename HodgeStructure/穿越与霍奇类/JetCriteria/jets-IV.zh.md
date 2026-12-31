# 厚化检验 IV　一个固定辅助乘积使二倍厚化等价于完整绝对过滤提升

**工作手证。** 本页给相对 $\overline{\mathbb Q}$ 的绝对微分提升一个有限的检测。它还没有从 K 理论直接产生环境代数循环。

设 $X/\mathbb C$ 光滑射影，$\dim X=n$，$1\le p\le n$。令 $x\in F^p H^{2p}_{\rm dR}(X/\mathbb C)$。所有数据取在某一有限生成子域 $K/k$ 上，$k=\overline{\mathbb Q}$。称 $x$ 有绝对过滤提升，指在某个这样的 $K$ 上能从 $X_K$ 相对 $k$ 的 $F^p$ de Rham 复形超上同调限制得到它。这也等价于可从某个光滑铺开底上相应的过滤类得到。以下取
$$
       S=\mathbb P^3\times\mathbb P^3,\qquad
       \theta=h_2^3-h_1h_2^2+h_1^2 h_2-h_1^3,\qquad
       W=X\times S,\quad x'=x\boxtimes\theta .
$$
记 $q=p+3$，取 $W$ 上任意光滑充分高次截面 $B$。$\theta$ 用代数 de Rham 陈类归一化，水平且非零，$\int_S\theta h_1^3=1$。$(h_1+h_2)\theta=0$。若 $n=2p$ 且 $x$ 对原极化本原，则 $x'$ 对积极化仍是**中次本原类**，在用该极化取得的 $B$ 的普通上同调中恒为零。

下列三项等价。
$$
 \begin{array}{ll}
 {\rm (a)} & x\text{ 有绝对过滤提升},\\
 {\rm (b)} & \nabla_{K/k}x=0,\\
 {\rm (c)} & r^{2q}_{2,q}(x')\text{ 有第一阶绝对提升，按 III 的定义}.
 \end{array}                                                            \tag{1}
$$
故 (c) 也等价于这枚二层限制有完整绝对过滤提升。它的第一阶提升只保留至多一份底微分。带任意多可能阶数的绝对兼容性，在这批输入上由一个明确的有限条件检测。

## 一　为什么可从第一阶返回

(a) 取与 $\theta$ 的外积后限制即给 (c)。由 III，若 $s=2q-\dim W=2p-n<0$，(c) 直接给 $\nabla x'=0$。若 $s\ge0$，因 $p\le n$ 有 $s<q-1$，故
$$
                 \nabla x' \in
                  \Omega^1_{K/k}\otimes F^{\,s+2(q-1-s)}H^{2q}(W)
                       =\Omega^1_{K/k}\otimes F^{n+4}H^{2q}(W).
$$
乘 $h_1^3$ 后沿 $S$ 积分，过滤净降三，得到
$$
                            \nabla x\in\Omega^1_{K/k}\otimes F^{n+1}H^{2p}(X)=0.
$$
故 (c) 推出 (b)。这里由 $X$ 与 $S$ 的 Künneth 识别及 $\theta$ 的水平性，$\nabla x'=\nabla x\boxtimes\theta$。没有将 $\mathbb C$ 中任一超越系数当作底常数。

## 二　用一份光滑紧化取回全部绝对过滤

现在证 (b) 推出 (a)，并保留系数。将 $X_K$ 铺开为光滑连通 $k$ 底 $D$ 上的光滑射影族 $\pi:\mathcal X\to D$，使 $K=k(D)$。可缩小底令 $x$ 延伸为 $F^p$ 子丛上的水平整体截面。取 $\mathcal X$ 的光滑射影紧化 $\overline{\mathcal X}$，在 $k$ 上完成。由给定的 $K\hookrightarrow\mathbb C$ 得到 $D_\mathbb C$ 上一枚复点，指定纤维就是原 $X$。

换到底域 $\mathbb C$ 后，代数水平截面给一份单值不变向量。[全局不变圈定理](https://webusers.imj-prg.fr/~fouad.elzein/Hodge.pdf#page=275)使它属于紧化上同调到纤维限制的像。源与纤维都光滑射影，严格性给
$$
       x\in \operatorname{im}\left(
          F^pH^{2p}_{\rm dR}(\overline{\mathcal X}/k)\otimes_k K
                        \longrightarrow H^{2p}_{\rm dR}(X_K/K)\right).
$$
确实先在 $\mathbb C$ 上得到包含，随后对由 $K$ 定义的线性像下降。选原像空间中的一批 $k$ 向量，其限制 $v_i$ 给这个像的一个 $K$ 基。每个 $v_i$ 都由总空间绝对类限制而来，故均水平。若 $x=\sum_i f_i v_i$，则
$$
                            0=\nabla x=\sum_i df_i\otimes v_i .
$$
故 $df_i=0$，而 $K/k$ 特征零且 $k$ 代数闭，得到 $f_i\in k$。因此 $x$ 已可从紧化上的一份 $k$ 过滤类限制得到，证 (a)。这一步不能仅从 $\mathbb C$ 上的线性像直接宣称原像可取代数数系数，关键是对基展开再用一次联络。

## 三　对原题的含义

若给定有理霍奇类的准确过滤读数 $r^{2q}_{2,q}(x')$，已由 $K_0(2B)\otimes\mathbb Q$ 中一枚类的第 $q$ 个陈特征给出，则由 III 与 (1) 得原类 $\nabla x=0$。更弱，只得到第一阶绝对过滤提升也有同样结论。反过来，$\nabla x=0$ 给绝对过滤提升，**没有证明**它来自 $K_0(2B)$，也没有证明 $x$ 来自 $K_0(X)$。

一个进一步的推论是，如果每份所需有理霍奇类都能得到这样的第一阶提升，那么原题可归到定义在 $k$ 上的光滑射影簇。理由是原类在所取铺开族上属于单值不变有理像。紧化上有理纯霍奇结构到纤维的态射在其像上可按极化分裂，故有一份有理霍奇原像。若已知所有 $k$ 定义的光滑射影簇经复换底后都满足原猜想，则在该紧化上实现，再向指定纤维拉回即可。这个推论涉及可能更高维的紧化，不能替代对 $k$ 定义簇的证明，也未断言所有有理霍奇类都已有第一阶提升。
