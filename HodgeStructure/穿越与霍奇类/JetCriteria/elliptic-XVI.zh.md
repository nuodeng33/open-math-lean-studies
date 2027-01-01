# 椭圆辅助曲线（十六）任意共同弧在每个过小参数上的最优统一次数幂

**工作手证，待复核。** 沿 [XIV](./elliptic-XIV.zh.md) 的形式弧 $\gamma_z$、$g=ra$、$e$ 与接触长度 $\mu$。置
$$
          u=\dim_\mathbb C\operatorname{span}_\mathbb C
                                      \{z_1,\ldots,z_a\},\qquad
          D=g+1-u .
$$
本页允许 $r=1$，不过当 $D=1$ 时只约束零维。对任意不可约约化子簇 $Z\subset G$，$k=\dim Z<D$，有
$$
        \boxed{\qquad
            \mu(Z)\ \le\ C e\,(\deg_L Z)^{D/(D-k)} .
                      \qquad}                                      \tag{1}
$$
常数只用固定的嵌入和群。因而 W1421 里使用同一条弧，若维数预算 $k$ 低于 $D$，要实现模 $t^m$ 的目标，则任一实际响应像的次数至少是 $(m/e)^{(D-k)/D}$ 的固定正倍。对每组 $r,a,u$，这个幂次都可在一条固定弧上对所有 $1\le k<D$ **同时取到**，且可取 $e=1$，见 [XVII](./elliptic-XVII.zh.md)。

## 一　下降时只用相对次数

固定任一 $m\ge1$，对所有不可约闭子簇 $V\subset G$ 记
$$
                       m_V=\min(m,\mu(V)).
$$
这不要求预先知道 $\mu(V)$ 有限。仍记 $\Delta_V=\deg_L V$。以下只对 $j=\dim V<D$ 使用接触估计。


若 $V$ 满足 [XV](./elliptic-XV.zh.md) 的 (1)，其中该页的实数为 $b\ge1$，则在 $m_V>e$ 时，必有 $j\ge1$ 和一族 $j-1$ 维子簇 $V_i\subset V$、正整数 $a_i$ 使
$$
       \sum_i a_i\Delta_{V_i}\le C_0 b\Delta_V,\qquad
                 m_V-e\le 2\sum_i a_i m_{V_i}.                     \tag{2}
$$
确实一个零维簇只能容许至多 $e$ 阶。相对次数条件给出沿 $V$ 消失且在一般点张满余法空间的次数至多 $C_M b$ 的方程。照 XIV 第五节给一形式加上全部复关系，在 $j<D$ 范围内第一节的叶弧反证成立。再用第二节的楔积和第三节的差商迹，得一枚次数 $\le C_0 b$ 的多项式 $F$，其在 $V$ 上不恒零，在正规化的导子内，沿 $\gamma_z$ 的消失阶至少 $m_V-e$。取其除子推前，按 XIV 式 (5) 的做法得 (2) 第一式。若某个 $m_{V_i}=m$，第二式当然成立。否则所有 $\mu(V_i)<m$，照 XIV 式 (6) 取各低维分量的最小阶方程，乘积平方除以 $F$ 即得第二式。

## 二　在所有可能的簇中同时择优

现在取 $m\le\mu(Z)$。设
$$
 d=\Delta_Z^{1/(D-k)},\qquad
 B_j=Q^{D-1-j}\quad(0\le j<D),\qquad
 A_0=1,\quad A_{j+1}=A_j d B_j ,
$$
其中 $Q>\max(1,4 C_0\deg_L G)$ 固定。考虑
$$
      R=\max_{0\le j<D,\ V\subset G,\ \dim V=j}
                        \frac{m_V}{\Delta_V A_j}.
$$
此处 $V$ 遍历全部不可约约化闭子簇，**不限制**于包含 $Z$ 或包含在 $Z$ 中的簇。正的最大值存在，因为 $m_V$ 为 $0$ 到 $m$ 间整数，固定 $m_V,j$ 后有最低的正整数次数。选一枚取到最大值的 $V$，记其维数为 $j$。与 $Z$ 比较得
$$
             \Delta_V A_j\le \Delta_Z A_k\le A_D .                 \tag{3}
$$

对任意 $W\subseteq G$ 包含 $V$，若其维数为 $s<D$，则 $m_W\ge m_V$，故
$$
                  \Delta_V \le \frac{A_s}{A_j}\Delta_W
                               \le(dB_j)^{s-j}\Delta_W .
$$
若 $s\ge D$，由 (3) 也得 $\Delta_V\le (dB_j)^{D-j}$。

若一枚环境射影空间里的不可约闭子簇 $W'$ 严格包含 $V$，取 $W'\cap G$ 中包含 $V$ 的任一不可约分量 $W$。按一般 Bézout 不等式，$\Delta_W\le(\deg_L G)\deg W'$。上两句给
$$
                 \Delta_V\le b^{\dim W'-j}\deg W',\qquad
                 b=(\deg_L G)d B_j.
$$
即使 $W=V$ 也正确。这正是 (2) 所需的环境相对次数条件。

若 $m_V>e$，按 (2) 有
$$
 \begin{aligned}
        m_V-e
        &\le2R A_{j-1}\sum_i a_i\Delta_{V_i}\\
        &\le 2 C_0(\deg_L G) R A_{j-1}d B_j\Delta_V
          =\frac{2 C_0\deg_L G}{Q}\,m_V<\frac12m_V .
 \end{aligned}
$$
这里用了 $B_{j-1}=QB_j$。因此无论 $m_V$ 起初有无超过 $e$，总有 $m_V\le2e$。从而 $R\le 2e$，故
$$
                m\le 2e \Delta_Z A_k
                   =2e\,d^D\prod_{j<k}B_j .
$$
这给出 (1)，且 $D\le g$，常数可同时取定。

## 三　有代数关系时的第二个阈值

再令 $v=\operatorname{trdeg}_\mathbb C\mathbb C(z_1,\ldots,z_a)$，$D_z$ 为这组坐标在 $\mathbb A^a$ 中的闭包的射影次数。则
$$
        \boxed{\qquad
          k\le g-v\quad\Longrightarrow\quad
          \mu(Z)\le C e(\Delta_Z D_z)^{(g+1)/(g+1-k-v)}.
                      \qquad}                                      \tag{4}
$$
这次照 XIV 第五节在 $G\times\mathbb A^a$ 考虑 $(\gamma_z,z)$，用 $g$ 枚 $\omega_{i\nu}-dT_\nu$ 和有理组合 $\sum c_\nu dT_\nu$。环境取其一份过原点的固定仿射图的通常射影闭包，取极大值时凡不过原点的簇都记零，正接触的簇必在该图内稠密。第一节的 (2) 仍成立，此时叶弧迫出的维数阈值为 $g+1$。对 $Z$ 与 $z$ 的闭包之积应用上节论证，维数为 $k+v$，次数至多固定常数乘 $\Delta_Z D_z$，得 (4)。

若 $v=u$，第一式较强。若 $v<u$，第二式还处理 $g+1-u\le k<g+1-v$。这里不声称 (4) 的指数最优。
