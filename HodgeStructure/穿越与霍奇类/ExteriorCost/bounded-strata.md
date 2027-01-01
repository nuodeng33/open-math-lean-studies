# 不等公共倍数也能一次写出各层全部可达子空间

沿[有界丛族](./bounded-contact.md)第 1 节的完整框架范围，记 $H=H^p(X,\Omega_X^p)/A^p_\mathbb C(X)$，$S_{m,j}$ 是第 $j$ 个读数在该商中的复张成。下文仅需该页的公式 $f$ 和主理想化，本页的有限公式不依赖 rank-slope-I、II 的严格界。

**结论。** 由同一组解消，存在有限张数据
$$
       (\mathbf u_\alpha,\mathbf e_\alpha,F_\alpha).
$$
两整数向量同长度、各坐标严格正，$F_\alpha\subseteq H$ 为有限维线性子空间。置
$$
     c_\alpha(m)=
         \min_{\substack{\mathbf b\ge\mathbf1\text{ 整数}\\
                          \mathbf u_\alpha\cdot\mathbf b\ge m}}
                                       \mathbf e_\alpha\cdot\mathbf b .
$$
则对**全部** $m\ge2,\ 0<j<m$，有
$$
               \boxed{\qquad
                 S_{m,j}=\sum_{c_\alpha(m)\le j}F_\alpha .
                          \qquad}                                 \tag{1}
$$
每项 $c_\alpha$ 在充分大后，按余数类都是斜率 $\min_i e_i/u_i$ 的一次函数。特别在每个厚度，有界族能出现哪些不同的读数子空间，可用同一张有限表和线性整不等式决定。这里不主张 (1) 中每个方向都由同秩单丛实现。若允许有限直和，复系数可吸收入自同态，故每份线性组合都有单丛实现，秩和约化允许范围随之改变。

## 一　把所有横向位次先完整记下

在一张主理想化上固定非空的正规交叉分层 $S_I$。其点正好落在编号属 $I$ 的各除子上，$I$ 非空。在该层任一点用局部解析参数 $(x_i:i\in I;y)$，$E_i$ 为 $x_i=0$，其他参数统记 $y$。写
$$
                \pi^*\tilde f=\sum_{\mathbf e}x^{\mathbf e}
                                                G_{\mathbf e}(y).
$$
因为函数在每一份 $E_i$ 上恒零，每个非零系数的 $\mathbf e$ 分量均严格正。对固定 $\mathbf e$，取所有这些参数图、所有中心点上的系数向量张成 $F_{I,\mathbf e}$。$y$ 的 Taylor 系数向量也都在同一子空间，因为局部改变中心点仍在 $S_I$，可用对偶泛函检验。只用有限 Taylor 项时，解析局部坐标代出的形式弧限制到有限层即为合法的代数弧。

先允许表含所有这些项，取 $\mathbf u=(u_i)_{i\in I}$。每个 $Z$ 上给定厚度 $m$ 的弧可依前页第四节提升到解消，中心落在某一层、接触阶为某个 $\mathbf b\ge\mathbf1$，满足 $\mathbf u\cdot\mathbf b\ge m$。沿弧代入上式，$t^j$ 项只可能使用 $\mathbf e\cdot\mathbf b\le j$ 的幂。这给 (1) 的包含方向。

反之，若 $\mathbf u\cdot\mathbf b\ge m,\ \mathbf e\cdot\mathbf b\le j$，取某个参数图中 $y$ 不动，$x_i=\lambda_i t^{b_i}$，$\lambda_i\in\mathbb C^\times$。读出的 $t^{\mathbf e\cdot\mathbf b}$ 项是有限多项式
$$
        \sum_{\mathbf e'\cdot\mathbf b=\mathbf e\cdot\mathbf b}
                        \lambda^{\mathbf e'}G_{\mathbf e'}(y).
$$
由线性插值，指定的 $G_{\mathbf e}(y)$ 就在这些值的张成中。各条弧上的自同态可先作幂零化，再乘 $t^{j-\mathbf e\cdot\mathbf b}$，得到第 $j$ 项的同一份读数。故 $F_{I,\mathbf e}$ 整体位于 $S_{m,j}$ 内。

## 二　有限化

对每个固定分层，用 $\mathbb C[x_i:i\in I]$ 上的有限秩自由模 $H\otimes\mathbb C[x_i:i\in I]$。用全部
$$
                     x^{\mathbf e} F_{I,\mathbf e}
$$
生成一份子模。由诺特性可只用有限多个原始项。比较多重次数可知，每个 $F_{I,\mathbf e}$ 都在所选指数 $\mathbf t\le\mathbf e$ 的 $F_{I,\mathbf t}$ 的和中。任何能付清 $\mathbf e$ 那项的 $\mathbf b$ 也能付清这些较小指数。因而 (1) 完全不变。图与分层均有限，得一张有限表。

这一步给出有限性证明，未假定已经知道全部代数类的基，未给出预先限定的最大 Taylor 次数。若要避开该未知空间，可把 $A^p_\mathbb C$ 换为前页第 5 节构造的 $A_0$，这时全部结论按该较小分母空间读取。

## 三　每份费用最终按余数平移

略去下标 $\alpha$，取 $\beta=e_i/u_i$ 最小的一枚位置。所有 $m$ 有
$$
               c(m)\ge\beta m,\qquad
               c(m+u_i)\le c(m)+e_i .
$$
后者只需在一份最优 $\mathbf b$ 的第 $i$ 项再加一。因此在每一余数类上，非负整数 $u_i c(m)-m e_i$ 单调不增，终会恒定，得所说的余数公式。若要具体界定从何时恒定，可在每个最优方案中逐项处理 $h\ne i$。只要 $b_h>u_i$，便能以 $u_h$ 份第 $i$ 项换走 $u_i$ 份第 $h$ 项，保持接触深度且不增加费用。于是只需列举 $1\le b_h\le u_i$，再选择最小的允许 $b_i$。特别当
$$
                          m>\sum_{h\ne i}u_i u_h
$$
时右边其余项都不足以满足厚度要求，且每个列举值中的最小 $b_i$ 在 $m$ 加 $u_i$ 时都增加一，故此后必有 $c(m+u_i)=c(m)+e_i$。

如果使用 rank-slope-II 的手证，还能按分层加强。任一 $F_{I,\mathbf e}\ne0$，则 $d e_i>u_i$ 对其中的**每个** $i$ 成立。因为取非零系数的一枚标量投影，按 $x_i$ 的初次阶至多 $e_i$；若 $e_i<u_i$，前页第 3 节可在 $E_i$ 一般点以单条横截弧测到该初次阶并用秩界。故一次多分量接触 $\mathbf b$ 在第 $j$ 项给出非零读数，必有
$$
                           dj\ge m+\sum_{i\in I} b_i .
$$
这是针对每一份实际可提升的路径的估计，包含中心落在除子交叠处的额外代价。
