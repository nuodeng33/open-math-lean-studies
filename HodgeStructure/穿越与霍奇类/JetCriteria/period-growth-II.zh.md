# 周期与大球二　两种幂率及确切的代数数周期实例

沿[第一份](./period-growth-I.zh.md)。记
$$
    \psi(H)=\min_{v\in\Lambda_L,\ 0<\|v\|\le H}|(v,y)|,\qquad
    \omega=\limsup_{H\to\infty}\frac{-\log\psi(H)}{\log H},
       \quad \widehat\omega=\liminf_{H\to\infty}
                            \frac{-\log\psi(H)}{\log H}.
$$
$\omega,\widehat\omega$ 允许无穷大。由于所有非零格向量的线性值都不为零，$\mu_y(R)\to\infty$，该结论由任意固定长度以内只有有限枚向量即知。

## 一　逐半径下确界的上下幂率

第一份的 $c(R)$ 满足
$$
            \liminf_{R\to\infty}\frac{\log c(R)}{\log R}
                      =\frac1{1+\omega},\qquad
            \limsup_{R\to\infty}\frac{\log c(R)}{\log R}
                      =\frac1{1+\widehat\omega}.                       \tag{1}
$$
只须处理 $\mu_y(R)$。给 $\gamma\ge0$，若 $\psi(H)\le H^{-\gamma}$，则
$\mu_y(H^{1+\gamma})\le2H$。若反而 $\psi(H)\ge H^{-\gamma}$，则 $\mu_y(H^{1+\gamma})\ge H$，分开长度超过 $H$ 及不超过 $H$ 的向量即可。分别用无界子列及所有充分大 $H$ 得 (1)，端点用极限，$\omega=0$ 时也可直接用固定向量给 $O(R)$ 上界。

总有 $\mu_y(R)\le C R^{1/d}$，这是 $d$ 维格中一条坐标拉长 $R$ 倍后取最短向量。具体取体积超过变换后余体积的球，两点模格相同作差。

$d=1$ 时 $\mu_y(R)\asymp R$。$d=2$ 时总有 $\widehat\omega=1$。事实上 $\psi(H)\le C/H$ 由两整数系数在一枚实单位区间上作鸽巢得到；也可在上述格估计中用 $R=(H/C)^2$。取 $\psi$ 严格下降的相邻两档 $H_i,H_{i+1}$ 上的最短见证 $v_i,v_{i+1}$。这样的各档无穷，且相邻见证不共线。二阶格行列式有固定正下界，在一枚坐标取 $(-,y)$ 的基下展开给
$$
                         H_{i+1}\psi(H_i)\ge c>0 .
$$
故令 $H$ 从下趋到下一档端点，得 $\widehat\omega\le1$。此处各 $H_i$ 取长度改变最小值的精确位置。下一份说明 $d\ge3$ 时这个刚性就不再成立。

## 二　真实 K3 中的选择

固定一个正偶数极化度和相应的原始有理标记。只用带极化 K3 周期映射的像含有非空通常开部；可用 [Huybrechts 第六章，书页 114 关于极化周期像的说明](https://ncatlab.org/nlab/files/HuybrechtsLecturesOnK3.pdf#page=114)，或从任一已知光滑极化曲面用局部 Torelli。下述选择可在像中任一给定非空通常开部里作。这里不要求所得曲面的定义域是数域。

先取其中一张由两枚有理向量张成的正二平面，因正定性是开条件，有理标架稠密。可令其两枚有理方向 $e,y_0$ 正交。再在 $e^\perp$ 中取含 $y_0$ 的任一 $d$ 维有理空间 $L$，$1\le d\le20$。
取有理基 $y_0,b_1,\ldots,b_{d-1}$。令 $\xi>0$ 满足 $\xi^d=2$，取足够小正有理数 $\delta$，置
$$
                y=y_0+\delta\sum_{j=1}^{d-1}\xi^j b_j.
$$
由 Eisenstein 判别，各系数在 $\mathbf Q$ 上线性独立，故 $L$ 正是 $y$ 的最小有理空间。取充分小的 $\delta$ 后周期在给定开部。此时
$$
               \rho(S)=21-d,\qquad c(R)\asymp R^{1/d}.                 \tag{2}
$$
前者由 $T$ 中有理 $(1,1)$ 部分恰为 $(\mathbf Qe+L)^\perp$ 及 Lefschetz $(1,1)$ 定理。后者只须给出下界。对 $0\ne v\in\Lambda_L$，$(v,y)$ 同乘固定正整数后是 $\mathbf Q(\xi)$ 中的非零代数整数。其它各共轭绝对值至多 $C\|v\|$，范数的绝对值至少一，故
$$
              |(v,y)|\ge c'\|v\|^{1-d}.
$$
以 $\|v\|$ 是否至少 $R^{1/d}$ 分开即证。特别 $d=20$ 给密度意义上靠近任一点的 Picard 秩一曲面，离开体积线的最低归一质量在所有大球恰为 $R^{1/20}$ 的量级。
