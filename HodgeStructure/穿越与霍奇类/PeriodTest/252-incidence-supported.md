# 252　高余维插值还可以扣掉一般成员的全部几何余级一

工作手证。沿 [251](./251-incidence-flag.md)。最大的差别是只计很一般成员光滑模型 $D$ 的
$$
             V=H^m(D,\mathbb Q),\qquad
             V_{\mathrm{eff}}=V/N^1H^m(D,\mathbb Q).                   \tag{1}
$$
$D$ 是各分量解消的不交并，以下取与总空间各支解消相容的模型。非约化重数只给各分量配对加正权。

**结论。** 在 251 的两条结论里，$2g$ 或 $r$ 都可直接换成 $\dim V_{\mathrm{eff}}$。算同过一般点数时可由此降低要求。固定支撑除原温和旗扫出的那些子簇和很丰沛除子外，只需添加一批固定低维来源在**参数底的一张一般 $k$ 维完全交**上扫出的像。

这里普通截断与交上同调各有用途。只用交上同调，看不到足够高外幂在边界上的消失。只用普通上同调层，低维来源在开底上读零，仍可能在边界留下带支撑的类。下面不假设高次 $H^k(B,j_*V)$ 注入开部，也不假设它注入交上同调。

## 一　先让原配对在两套群上都可计算

保留 251 的光滑射影 $B^a$、$X^n$、$n=k+m$、平坦关联 $Y$、$l\in H^{2k}(B)$ 与旗给出的 $Z_0$。对 $Y$ 顶维各分量取光滑射影解消并取不交并，得
$$
                 f':Y'\to B,\qquad e':Y'\to X,\qquad \dim Y'=a+m .
$$
不要求 $f'$ 等维。在稠密开部 $j:U\hookrightarrow B$ 上它光滑，写 $\mathbb V=R^m f'_*\mathbb Q|_U$，其带重数配对 $Q$ 为各分量积分之和。

对在 $Z_0$ 上限制为零的 $\alpha$，由 251 取普通截断的提升，再由 $Y'\to Y$ 拉回普遍提升。沿最高层和限制到 $U$ 的伴随箭头得到
$$
  \mathbb H^n(B,\tau_{\le m}Rf'_*\mathbb Q)
    \longrightarrow H^k(B,R^m f'_*\mathbb Q)
    \longrightarrow H^k(B,j_*\mathbb V),\qquad x'_\alpha\longmapsto t_\alpha .
$$
最后一项的 $j_*$ 为普通层直像。这里须从 $Y$ 的提升拉回，不能先解消后按等维申请旗。按 251 的原配对直接有
$$
             Q(t_\alpha,t_\beta)=(-1)^{km}(\alpha,\beta)l .          \tag{2}
$$
理由是 $R^m f_*\mathbb Q_Y\to j_*\mathbb V$ 拉回的普通层配对与 251 之配对在 $U$ 相同，两者以常值层为靶，遂在 $B$ 相同。缩小 $U$ 不会改变 (2)。

记 $I(\mathbb V)=j_{!*}(\mathbb V[a])[-a]$，即从零次起的交复形，记
$$
     \bar t_\alpha\in IH^k(B,\mathbb V)=\mathbb H^k(B,I(\mathbb V))
$$
为经 $j_*\mathbb V=\mathcal H^0 I(\mathbb V)\to I(\mathbb V)$ 的像。这里用交复形构造的最低层性质，在正常光滑底上由零次截断逐层延拓即得。由交复形的 Verdier 配对
$$
       I(\mathbb V)\otimes I(\mathbb V)\longrightarrow\mathbb Q_B
$$
得到 $\bar t_\alpha,\bar t_\beta$ 的配对也是 (2)。约定使该箭头在 $U$ 正是 $Q$。拉回到两份最低层后为普通层到常值层的映射，仍由 $U$ 上的值唯一确定。

## 二　低维来源在交复形上的读数为零

取有限多份光滑射影 $Z_i$，有到 $Y'$ 的态射 $b_i$，记 $g_i=f'b_i$，要求在 $U$ 上为光滑射影，具有相对维数 $m-c_i$，$c_i>0$。其在各光滑纤维上给出
$$
   b_i^*:\mathbb V\longrightarrow\mathbb L_i
                            =R^m g_{i*}\mathbb Q|_U .
$$
按 主册 W1065 §2 所用的铺开办法，可取这些像的配对对偶（逐分量按非零重数修正）张满很一般成员的几何余级一 $\mathbb W$。具体地，在带全部原始数据的可数代数闭域上取很一般点，在该点选择有限多份真闭支撑解消，其推前张满 $N^1$。将所选数据沿有限型扩张铺开，取共同连通光滑参数开部，拉回映射的联合秩不变。再在几何泛纤维取闭点，得到主底有限扩张。将得到的光滑族连同映射作图紧化、解消；合成到原底时一般纤维是有限多个共轭来源的不交并。全部像仍属于 $N^1$，秩至少为原来所选的数，故很一般点上正好张满。可将各分量相对很丰沛截面也列入来源。

取 $B$ 上一般的 $k$ 维很丰沛完全交 $T$，$k=a$ 时直接用 $B$。给 $\alpha$ 的消失条件另加
$$
                        \alpha|_{e'b_i(g_i^{-1}T)}=0 .
$$
这些闭集维数最多 $k+m-c_i<n$，因为一般切割使逆像有预期维数或为空。其效果是
$$
                       b_i^*\bar t_\alpha=0
                                \quad\text{于 }IH^k(B,\mathbb L_i).     \tag{3}
$$

证明 (3) 时，先将 $x'_\alpha$ 送到 $\mathbb H^n(B,\tau_{\le m} Rg_{i*}\mathbb Q)$。再取一枚分解定理给出的箭头
$$
                Rg_{i*}\mathbb Q\longrightarrow I(\mathbb L_i)[-m]
$$
在 $U$ 上的第 $m$ 次为恒等。它来自 $Z_i$ 光滑时分解定理中的全支撑直和项，可在 $U$ 上按同构修正后取投影。将箭头限制于普通 $\tau_{\le m}$，它必经 $R^m g_{i*}\mathbb Q[-m]\to j_*\mathbb L_i[-m]$。这是因为源最高只到 $m$，靶最低即 $m$，对应的普通层映射到 $j_*\mathbb L_i$ 又由开部唯一决定。因而投影送 $(e'b_i)^*\alpha$ 到的正是 $b_i^*\bar t_\alpha$。

将投影限制到 $T$，左侧按适当换底，所给类已为零。右侧的交复形在一般切片上的限制按零次归一不带移位，且
$$
               IH^k(B,\mathbb L_i)\ \longrightarrow\
               IH^k(T,\mathbb L_i|_{T\cap U})
$$
单射。确实逐刀对移位反常层用仿射补集的弱 Lefschetz，切到恰 $k$ 维时的最后一步仍单。可参 [de Cataldo–Migliorini，定理 1.6.1、命题 2.6.1 与注记 2.6.3](https://arxiv.org/pdf/0712.0349#page=29)。故 (3) 成立。不需要解消或有限换底后全体纤维的 $N^1$ 恒秩。

## 三　回到普通层，然后才取高次行列式

$\mathbb W$ 含各成员的全部非本原项，故由本原偏极与配对的正权，
$$
           \mathbb V=\mathbb W\oplus\mathbb W^\perp,\qquad
           \mathbb W^\perp=\bigcap_i\ker b_i^* .
$$
这些等式在很一般纤维核实即为局部系统等式，必要时缩小 $U$。$\mathbb W\to\bigoplus_i\mathbb L_i$ 为分裂单射，由光滑射影族上同调局部系统的半单性。因此施交复形和全局上同调后仍为分裂单射。由 (3)，$\bar t_\alpha$ 在 $\mathbb W$ 上的投影为零。

为避免把普通层直像和交复形混为一谈，现令
$$
               t'_\alpha=\operatorname{pr}_{\mathbb W^\perp}t_\alpha
                       \in H^k(B,j_*\mathbb W^\perp).
$$
其在 $IH^k(B,\mathbb V)$ 中的像与 $t_\alpha$ 的像相同。由第一节最低层配对的相容性，
$$
                 Q(t'_\alpha,t'_\beta)=(-1)^{km}(\alpha,\beta)l .
$$
此时对**普通层的张量**可作泛秩判定，得到与 251 完全相同的两种结论，所需的秩只为 $\operatorname{rk}\mathbb W^\perp=\dim V_{\rm eff}$。这里绝未在交复形上把开部的高外幂消失直接延拓到闭底。

例如一般成员的解消为曲面时，$r$ 可用各曲面二次 Betti 数减各自 Picard 数之和。若 $r=0$，只须原簇一般点落在一份成员上，就得到全部中次有真闭支撑。这一极端还可由对 $k$ 维切片取分解定理直接说明。正秩时，新的输入是**同时**经过多点。
