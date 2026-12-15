# U59：三次与四次之间，有限伸缩的对角上界和四维 Hermite 切势

**结论边界。** 给出 $3<q<4$、任意 $c>0$ 的连续指数伸缩**下界** (10)，可和 [U49 §4](U49-upper-near-three.md) 的三角表**上界**对撞。所用量全部是两个标量谱点上的二阶矩阵函数及四元线性方程。第 4 节给出一组足以排除严格两列极值的标量条件，但**未证明该条件覆盖全域**，亦未宣称已证一般两列。经典，未 Lean。

## 1. 二阶 Taylor 余量与对角方向

置 $K=q-1\in(2,3)$。$R\succeq0$ 任意有限维，$P$ 正交投影，
$$
 \Gamma_R(x)=\operatorname{tr}\big(R^{1/2}(I+(x-1)P)R^{1/2}\big)^q,\qquad
 L_R(c)=\frac{\Gamma_R(1+c)-\Gamma_R(1)-qc\operatorname{tr}P R^q}{qc^2},
 \quad L_R(0)=\Gamma_R''(1)/(2q).
$$
零谱可限制在 $R$ 的支撑求导。对有限支撑概率测度 $\nu=\sum\nu_j\delta_{z_j}$，$z_j\ge0$，令 $B=\operatorname{diag}(z_j)$，$e_j=\sqrt{z_j\nu_j}$，$m_b=\int z^b\,d\nu$。用 $B+c ee^*$ 代替上面的伸缩，即定义
$$
 L_\nu(c)=\frac{\operatorname{tr}(B+c ee^*)^q-\operatorname{tr} B^q-qc m_q}{qc^2}
$$
及 $c=0$ 连续值。零权原子可随意补入。固定 $T\ge1$，记
$J_R=L_R(c)-T L_R(0)$，$J_\nu=L_\nu(c)-T L_\nu(0)$。

**引理。** 在 $PRP$ 的任一正交谱基（取在 $\operatorname{ran}P$ 上）中，记其向量对 $R$ 的谱分布为 $\nu_i$，则
$$
            J_R\le\sum_i J_{\nu_i}.                                \tag{1}
$$
且 $J_\nu$ 关于谱值 $q$ 次齐次，在固定 $m_1$ 的概率集上对概率权凹。秩一投影时 (1) 等号。

证明：正数 $z^q$ 为正常数乘
$$
 \int_0^\infty u^{q-1}
     \left[\frac zu-\frac{z^2}{2u^2}+\frac{z^3}{3u^3}-\log(1+z/u)\right]du.
$$
由逐谱伸缩即可。写 $X=PRP$、$Y=PR^2P$、$D=PR(R+uI)^{-1}P$ 为行内压缩。行列式引理和迹多项式展开给 $J_R$ 的被积函数（略去公共正数及 $u^{q-1}$）
$$
 \operatorname{tr}\left\{(1-T)\left[-\frac{X^2}{2u^2}+\frac{XY}{u^3}\right]
       +\frac{c X^3}{3u^3}+\frac{cD-\log(I+cD)}{c^2}-\frac T2D^2\right\}.
 \tag{2}
$$
扣掉的一次项是 $qc\operatorname{tr} P R^q$；$c=0$ 对应同式中对数余量的二次系数。逐项组合的积分合法：零端 $D\preceq I$，至多 $O(u^{-3})$；无穷端 $D=X/u-Y/u^2+O(u^{-3})$，三阶以内各项抵消，且在 $c$ 的任意非负紧区间一致。对分布同样成立，此时 $X=m_1,Y=m_2,D=\int z/(z+u)d\nu$。后两项作为 $D$ 的标量函数，二阶导为 $(1+cD)^{-2}-T\le0$。在 $X$ 的谱基作对角 Jensen 得 (1)，因为 $\operatorname{tr}XY=\sum_i m_1(\nu_i)m_2(\nu_i)$。在固定 $m_1$ 时多项式项关于权线性，其余为凹。秩一时直接对照 (2)。齐次由定义。

## 2. 参考变分

令 $H\succ0$ 二阶，$H_{12}>0$，谱值 $1,t$，$0<t<1$，首轴谱分布 $\nu_*=\omega\delta_1+(1-\omega)\delta_t$。置
$$
 h=m_1(\nu_*)=H_{11},\qquad u_*=m_K(\nu_*)=(H^K)_{11}.
$$
在此二点上取 $B,e$ 如上。对 $b=0,c$，记 $B+b ee^*$ 的各谱值为 $\lambda$，正交谱投影为 $E_{b,\lambda}$。定义
$$
 g_b(z)= z\sum_\lambda \langle e,E_{b,\lambda}e\rangle
                         \frac{z^K-\lambda^K}{z-\lambda}.            \tag{3}
$$
一阶差商同点取导。则 $L_\nu(b)$ 在 $\nu_*$ 的一阶变分为 $g_b$，故 $J_\nu$ 的变分为 $g_c-Tg_0$。

确实在任意扩大的固定支撑上先取正权。对 $\nu_j$ 微分，除去 $qb$ 后，迹幂的导数为
$\sqrt{z_j/\nu_j}[(B+b ee^*)^K e]_j$。减掉 $z_j^q$，再除以 $b$。用
$$
 [(B+b ee^*)^K-B^K]_{ji}
   =b e_j\sum_\lambda \frac{\lambda^K-z_j^K}{\lambda-z_j}
                               (e^* E_{b,\lambda})_i
$$
即得 (3)。实向量表示已足够，因为这里是标量分布。右侧连续延至各权为零（以谱函数演算看同点差商）及 $b=0$；沿线段积分即可把变分结论延至边界，零谱亦然。也可由 $L_\nu(0)=\tfrac12\sum_{i,j}\nu_i\nu_j z_i z_j (z_i^K-z_j^K)/(z_i-z_j)$ 复核。

## 3. 有保证的全半轴支撑

唯一选取 $a,b,d,e_0$ 使
$$
 \Pi(z)=a+bz+d z^K+e_0 z^q+T g_0(z)-g_c(z)                            \tag{4}
$$
在 $t,1$ 同时双零。唯一性因为对前四项求两次导并乘 $z^{2-K}$ 后只是仿射函数；两个双零迫其有两个不同零点，因而前四项组合恒零。

给出足以保证 $\Pi\ge0$ 的显式选择。令
$$
 k(v)=\int\frac z{z+v}\,d\nu_*(z),\qquad
 \alpha(v)=h-vk(v)=\int\frac{z^2}{z+v}\,d\nu_*(z).
$$
若
$$
 T\ge1,\qquad
 \psi(v):=(T-1)\alpha(v)-\frac{cv\,k(v)^2}{1+c k(v)}\ge0
                                      \quad(v>0),                     \tag{5}
$$
则 $\Pi(z)\ge0$ 对一切 $z\ge0$ 成立。特别可取 $T=1+c$，因为
$v k(v)^2\le\alpha(v)\int v/(z+v)\,d\nu_*\le\alpha(v)$。

证明：设 $d\mu(v)=\sin(\pi(K-2))v^{K-2}\,dv/\pi$。对 $b=0,c$ 写
$\alpha_b=h-vk(v)/(1+b k(v))$。秩一求逆公式给
$\alpha_b=\sum_\lambda\langle e,E_{b,\lambda}e\rangle\lambda/(v+\lambda)$。于是
$$
 g_b(z)= h z^K+z\sum_\lambda\langle e,E_{b,\lambda}e\rangle\lambda^{K-1}
                   +\int_0^\infty \alpha_b(v)\frac{z^2}{z+v}\,d\mu(v).
 \tag{6}
$$
具体地，分离 $z^K$ 后用
$z(z^{K-1}-\lambda^{K-1})/(z-\lambda)=z\lambda^{K-2}
 + z^2(z^{K-2}-\lambda^{K-2})/(z-\lambda)$；
末差商由 $0<K-2<1$ 的幂积分给出。两端收敛；对正紧 $z$ 可逐次微分。

由于 $T\alpha_0-\alpha_c=\psi$，对 (4) 作两次导再乘 $z^{2-K}$，除去仿射项，恰为
$$
 \int_0^\infty \psi(v)\frac{2v^2z^{2-K}}{(z+v)^3}\,d\mu(v).           \tag{7}
$$
在 (5) 下此函数凸；事实上 $\psi$ 不恒零时严格凸，因为被积的两个正幂倒数皆减而凸。若 $\psi=0$ 恒成立，(6) 与唯一性给 $\Pi=0$。否则由 Rolle，$\Pi''$ 在 $(t,1)$ 至少两个不同零点，故由严格凸性恰有两个，正负正依次排列；$\Pi'$ 在 $t,1$ 消失，从而 $\Pi>0$ 在正半轴除两节点外处处成立。零端用连续性。该证明不限制参考谱间距、维数、实际矩阵的零谱。

## 4. 在两列问题中的明确接口

以下可取 (5)，或用任何 $T\ge1$ 另证 (4) 非负。置
$$
 \beta=d/h,\qquad \sigma=\frac{b-\beta u_*}{q h^{q-1}},\qquad
 \mathcal E(\nu)=
   e_0 m_q+\beta m_1m_K+\sigma m_1^q-J_\nu.                          \tag{8}
$$
其在 $\nu_*$ 的一阶变分加常数即 (4)，在固定 $m_1$ 上凸；同次伸缩给
$q\mathcal E(\nu_*)=\int z\Pi'(z)d\nu_*=0$。此处也可直接谱值微分 (2) 或 (3)（在两正节点处连续）。故先把任意非零分布缩放至 $m_1=h$，由切平面得 $\mathcal E\ge0$，再同次恢复；全零分布显然。

令 $A$ 与 $H$ 先满足 [R10](R10-continuous-upper-wy.md) 假设，即同 $q$ 次总质量、原始行伸缩上界。于是 $\operatorname{tr}P A^q=\operatorname{tr}P H^q$。写
$$
 \Delta=\mathcal C(A)-\mathcal C(H),\qquad
 a_*=\tfrac12(\Gamma_H-\Gamma_A)''(1)
          =\tfrac q2[\mathcal D_q(A)-\mathcal D_q(H)] .
$$
在 $PAP$ 谱基用 (1)、(8)，再减去取等的标量端；注意
$\sum m_1m_K=\operatorname{tr}P A^q-\mathcal C(A)$，故
$$
 \frac{\Gamma_H(1+c)-\Gamma_A(1+c)}{qc^2}\ \ge\
      T a_*/q+\beta\Delta+\sigma(h^q-\operatorname{tr}(PAP)^q).       \tag{9}
$$
这一步中 $T$ 是切势的实参数而非原题块表。

现取 [U56](U56-all-spectrum-conditional-exclusion.md) 的严格上界全局极值设定，用一般 $q\in(3,4)$、$p=2q/(q-1)$；将 $A,H$ 及 $Z=A/\gamma$ 同除以原 $H$ 最大谱值，使 $H$ 的谱正是 $1,t$。所有 $q$ 次量同次重定。写 $m_*=\gamma^{-q},\ \zeta=1-m_*$，
$D_i=H_{ii}^q-\operatorname{tr} Z_{ii}^q\ge0$。令 $F(x)=\Gamma_H(x)-\Gamma_Z(x)$，则
$$
 \boxed{\quad
 \frac{F(1+c)}{q c^2}\ge
 m_*\left[T a_*/q+\beta\Delta\right]+\sigma D_1
  +\zeta\left[\frac{\Gamma_H(1+c)}{qc^2}-\sigma h^q\right].
 \quad}                                                              \tag{10}
$$
特别地，$a_*/q\ge\tau\Delta$，其中 $\tau$ 是 [U51](U51-wigner-yanase-support.md) 的系数 $c_{\rm U51}/2>0$，由 R10 的 $\mathcal W(A)\ge\mathcal W(H)$ 即得。若两列且 $1+c$ 是 [U49 §3](U49-upper-near-three.md) 的匹配点，记该处三角测试系数为 $\theta=\tau_{\rm chol}^2 H_{22}^{1-q}$，$l=H_{22},\ v_*=(H^K)_{22}$。U49 §4 给 $F(1+c)\le\theta D_2$，U56 (3) 的同一 Hölder 证明给 $D_2\le q l^K\Delta/v_*$。所以例如下列**充分条件**将排除此极值：
$$
 \sigma\ge0,\qquad \frac{\Gamma_H(1+c)}{qc^2}\ge\sigma h^q,\qquad
 c^2m_*(T\tau+\beta)>\theta l^K/v_* .
$$
也可将 $\zeta$ 项保留并以 $\Delta\le (H^K)_{12}(\sqrt{hl}-H_{12})/2$ 处理。这里没有证明充分条件总能满足；(5) 的有保证选择 $T=1+c$ 在大伸缩时可损失有效系数。剩余工作是选更尖锐的 $T$ 和利用两个接触方向的额外约束，而不是把本引理当成全区间结论。
