# 椭圆辅助曲线（十一）一批不同长度的稠密方向，全混合截断的最小次数

**工作手证，待复核。** 对 $1\le i\le b$，设 $G_i$ 是 $g_i\ge1$ 维复阿贝尔簇，$L_i$ 很丰沛，$\gamma_i(t_i)$ 是过零点的一条稠密形式群直线。各因子不要求不同源。置
$$
            G=\prod_i G_i,\quad L=\boxtimes_i L_i,\quad
                    g=\sum_i g_i,\qquad \gamma=(\gamma_i)_i .
$$
给整数 $m_i\ge2$，取全混合截断
$$
             R=\mathbb C[t_1,\ldots,t_b]/(t_1^{m_1},\ldots,t_b^{m_b}).
$$
给定 $b\le k\le g$。求包含 $\gamma|_R$ 的 $k$ 维整闭子簇的最小 $L$ 次数，要求该喷射可延拓为子簇内的一份实际形式映射
$$
                       \operatorname{Spec}\mathbb C[[t_1,\ldots,t_b]]
                                                  \longrightarrow Z .
$$
在 $Z$ 光滑时后者自动成立，允许 $Z$ 奇异时保留这条要求。若参数维数小于 $b$，带延拓的实现不可能，因为切向秩是 $b$，且延拓给出的形式像闭包维数至少为 $b$。

定义 $\lambda_i=m_i^{1/g_i}$。将每个 $\lambda_i$ 按 **$g_i-1$ 次**重复，得到从小到大的序列
$$
                        \mu_1\le\cdots\le\mu_{g-b}.
$$
则最小次数满足
$$
                    \boxed{\quad
       \delta_k(m_1,\ldots,m_b)\asymp
                        \prod_{\nu=1}^{g-k}\mu_\nu .\quad}          \tag{1}
$$
空积为一。常数只依赖 $(G_i,L_i)_i$。上界可同时取得 $Z$ 光滑。结论的关键是重复数比各因子维数少一。只对截断向量空间数维数，不能给出不同长度时的正确乘积。

## 一　上界

在所取的 $g-k$ 个最小值中，记第 $i$ 个因子使用了 $c_i$ 份，故 $0\le c_i\le g_i-1$。取 $Z_i\subset G_i$ 维数 $g_i-c_i$，用 [IX](./elliptic-IX.zh.md) 的光滑构造，$c_i=0$ 时直接取 $G_i$。令 $Z=\prod Z_i$，把各因子的延拓各自放在 $t_i$ 槽即可。由外积极化，积的次数为各次数之积乘一个仅依赖维数分配的多项式系数
$$
                             \frac{k!}{\prod_i(g_i-c_i)!}.
$$
这给出 (1) 的上界。

## 二　用实际延拓在每个方向重复一批低阶首项

取任意实现 $Z$，记一份实际延拓为 $\sigma$。对多变量形式环赋权
$$
                            \operatorname{wt}(t_i)=1/m_i .
$$
$\sigma$ 与 $\gamma$ 在 $R$ 中相同，故任何局部截面在同一局部标架下的两份拉回之差都在权至少一处。于是，若某个因子 $G_i$ 上的截面沿 $\gamma_i$ 的首项为 $t_i^a$，$a<m_i$，它沿 $\sigma$ 的首项仍只有这一枚单项式。此处允许 $\sigma$ 在截断以外任意混合变量。

任取整数 $d\ge1$。对每个因子令
$$
         b_i=\lfloor\min(d,\lambda_i)\rfloor,\quad
           n_i=\max(2,b_i^{g_i}),\qquad R_i=\lfloor d/b_i\rfloor .
$$
有 $2\le n_i\le m_i$。按 IX 式 (3)，存在共同的正整数 $C$，使 $L_i^{Cb_i}$ 在 $\gamma_i$ 上可分别取得 $0,\ldots,n_i-1$ 的每个首项。若需增加次数就乘在原点可逆的截面。将这些截面任选 $R_i$ 份相乘，再把总次数补到 $Cd$，因 $R_i b_i\le d$ 可以作到。沿 $\sigma$ 的各个首项因此取得
$$
                        t_i^a,\quad 0\le a\le R_i(n_i-1).
$$
虽然乘积后权可能已很高，但实际形式环中的首项相乘仍是首项。若只允许截断环本身而无延拓，这一步不成立。

现在取各因子这些截面的所有外积，沿 $\sigma$ 得到互不相同的首项。它们在 $Z$ 上线性无关，因为任何有限非零关系中最低权处是不同单项式的非平凡线性组合。于是由 IX 式 (4) 的一般截面数上界有
$$
 \begin{aligned}
       \deg_L Z\binom{Cd+k}{k}\ &\ge h^0(Z,L^{Cd})\\
                         &\ge \prod_i(1+R_i(n_i-1))\\
                         &\gg d^b\prod_i\min(d,\lambda_i)^{g_i-1}.
 \end{aligned}
$$
最后一行用 $R_i\ge d/(2b_i)$，$n_i-1\ge b_i^{g_i}/2$。故
$$
                   \deg_L Z\gg
                  d^{b-k}\prod_{\nu=1}^{g-b}\min(d,\mu_\nu).
$$
$k<g$ 时取 $d=\lfloor\mu_{g-k}\rfloor$，后面 $k-b$ 个因子恰好抵消 $d^{b-k}$，前面的至多损失固定比例。$k=g$ 时结论显然。下界得证。

## 三　一般下集。只需保留各坐标轴的情形

给任意有限下集 $\Delta$，其中每个轴至少有一次项。令 $m_i$ 是第 $i$ 条轴从零算起的长度。凡是
$$
   \{\alpha:\ \sum_i\alpha_i/m_i<1\}\subseteq\Delta ,
$$
上面的**整个证明**不变。因为越界单项式都有权至少一，而直积上界甚至给出包住 $\Delta$ 的整张矩形表。特别总次截断亦有 (1)。更一般地，若存在一个固定 $0<\epsilon\le1$，使每一项 $\sum_i\alpha_i/m_i<\epsilon$ 都在 $\Delta$，则仍有同阶公式，常数可依赖 $\epsilon$。取新权
$$
                 w_i=\min(1/2,\ 1/(\epsilon m_i)).
$$
每份越界单项式的权都严格大于 $1/2$。若含有权 $1/2$ 的变量，因各轴一次项都已保留，总权严格更大。若不含，则按假设至少为一。故对每个位置可以采用长度 $\max(2,\lceil\epsilon m_i/2\rceil)$ 的全部首项，权均不超过 $1/2$。在第二节用这一份可用长度替代 $m_i$，仍得所需下界。

最后对**任意**下集，当限制为 $g-k$ 张外积线丛 $\boxtimes_i L_i^{d_{ji}}$（$d_{ji}\ge0$）截面定义的光滑完全交时，也有 (1)，不要求保留任何混合项。第一节上界已是此类。对下界，若第 $j$ 条方程沿第 $i$ 个因子轴的限制在原点有非零一次微分，则该限制截面不恒为零，且沿 $\gamma_i$ 的消失阶至少 $m_i$。故由 IX 式 (2)
$$
                               d_{ji}\gg\lambda_i .
$$
各方程在原点的微分独立，并在每一份 $G_i$ 方向上消去 $u_i$，故它们落于 $\bigoplus_i u_i^\perp$。每个直和项的维数为 $g_i-1$。取这一微分矩阵的一个满秩子式，其行列式展开至少有一项非零。于是能对每条方程指定一个 $i(j)$ 使上述下界成立，且每份 $i$ 至多使用 $g_i-1$ 次。

记 $h_i=c_1(L_i)$ 的拉回。于是
$$
          \deg_L Z=\int_G
             \left(\sum_i h_i\right)^k \prod_j\left(\sum_i d_{ji}h_i\right)
                   \gg \prod_j d_{j,i(j)}
                   \gg \prod_{\nu=1}^{g-k}\mu_\nu .
$$
因为给定匹配项可以由前面 $k$ 个因子填到每个 $h_i^{g_i}$，且所有项非负。

若只给很稀疏的下集，又允许任意非完全交，第三节末段的下界没有自动推广到这样的参数。
