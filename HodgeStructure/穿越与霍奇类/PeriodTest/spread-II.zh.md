# 很一般截面的独立复核 II　所有边界维数上的最低权提升

沿用 I。只需实在的平坦截面 $e'\in H^0(T',\mathcal V^M)$，其某一纤维的权至多 $M$。它由有理霍奇提升铺开，当然满足该条件。记
$$
          \mathcal V^j_t=H^j(X,Y_t\setminus B_t).
$$

## 一　低次相对项不会吃掉平坦截面

有
$$
                \text{当 }j<M\text{ 时， }\mathcal V^j
                           \text{ 的权均不低于 }j .
 \tag{1}
$$
事实上，从对的正合列，唯一可能带更低权的部分来自
$$
       \operatorname{coker}
            (H^{j-1}(X)\to H^{j-1}(Y_t\setminus B_t)).
$$
$Y_t$ 光滑射影，故开部最低权 $j-1$ 来自 $H^{j-1}(Y_t)$，而 $j-1<M-1$，由弱 Lefschetz 已全来自 $X$。所以此余核权至少 $j$，证明 (1)。此处不要求 $B_t$ 是完全交或有维数上界。

取总相对群的 Leray 谱序列
$$
 E_2^{i,j}=H^i(T',\mathcal V^j)
   \ \Longrightarrow\
 H^{i+j}(X\times T',\mathcal Y_{T'}\setminus B').
 \tag{2}
$$
它与混合霍奇结构相容。在 I 的光滑分层上，可直接取相对直像锥的混合霍奇模截断。各层都是局部系统，通常截断与 perverse 截断只差统一的底维移位。对底施普通直像至点即得 (2)。对权至少 $w$ 的可容许变分 $\mathcal V$，$H^i(T',\mathcal V)$ 的权至少 $w+i$。例如按变分权逐次延拓，纯重 $w$ 片对应纯重 $w+\dim T'$ 的光滑霍奇模，普通直像保持权下界，第 $i-\dim T'$ 次上同调就给 $w+i$。背景可参见 [Saito 的混合霍奇模综述](https://arxiv.org/abs/1605.00435) 及 [Peters–Saito 的最低权定理](https://arxiv.org/abs/0812.2132)。

平坦截面到某一纤维的求值是混合霍奇结构单射。可直接用到点的限制，或用光滑变分的固定部分定理。故 $e'\in W_M E_2^{0,M}$。对所有 $r\ge2$，其出微分目标
$$
        E_r^{r,M-r+1}\quad\text{为 }
        H^r(T',\mathcal V^{M-r+1})\text{ 的子商}
$$
按 (1) 的权至少为 $r+M-r+1=M+1$。因此全部微分在 $e'$ 上为零。没有入微分。由边缘映射的严格性，可取整体原像
$$
 \widetilde e\in W_M H^M(X\times T',\mathcal Y_{T'}\setminus B').
$$
无需声称 $\widetilde e$ 本身是有理霍奇类，因为这里只用它的权下界截断和绝对像。

## 二　有限迹和整个开参数空间

令 $D_U\subset\mathcal Y_U$ 为 $B'$ 沿有限态射的像。它在开部内闭，维数至多 $a+b$。$\widetilde e$ 在 $X\times T'$ 的绝对像限制到 $\mathcal Y_{T'}\setminus B'$ 为零；特别在 $\mathcal Y_U\setminus D_U$ 的全部有限逆像上为零。因此把此绝对像沿 $\operatorname{id}_X\times f$ 作迹除以次数，得到
$$
 \alpha\in W_M H^M(X\times U),\quad
 \alpha|_{X\times u}=\lambda,\quad
 \alpha|_{\mathcal Y_U\setminus D_U}=0.
$$
先删去每张分支的**总像**是必要的，未删去时 $B'$ 未必是有限逆像。$W_i H^i(U)$ 是光滑紧化 $\mathbb P^a$ 的像。令 $U$ 再位于一张仿射参数图中，全部正次最低权随之为零。Künneth 给 $\alpha=\operatorname{pr}_X^*\lambda$。

在小边界 $b\le n-1$ 时可完全不用本页 (2) 的权论证。因 $B_t$ 在 $Y_t$ 中余维至少 $n$，$H^j_{B_t}(Y_t)$ 对 $j<M$ 为零，结合通常弱 Lefschetz 直接得 $\mathcal V^j=0$ 对 $j<M$。边缘映射为满射，再用 MHS 严格性取最低权原像即可。即使只选任一整体提升，在开参数基底的 Künneth 正次数项也与纯重 $M$ 的常值项权分离，不能抵消后者。
