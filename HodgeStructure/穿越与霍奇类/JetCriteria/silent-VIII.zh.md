# 参数降到约化曲线，首次检出的阶数完全不变

**工作手证，待独审。** [silent-VII](./silent-VII.zh.md) 已给出恰在预定截断首显的射影参数。这里把参数降到一维。令 $d\ge1$ 为树深，$A=\lfloor(d+3)/2\rfloor$。存在一张约化射影曲线 $C$，其不可约分量全为射影直线，只有一个奇点，且存在
$$
  \eta_C\in H^1(C,\mathcal O_C),\qquad
   \eta_C\in \operatorname{im}H^1(D(C)/F^j)
                             \quad\Longleftrightarrow\quad j\le A . \tag{1}
$$
这里及以下符号 $D(Z)$ 表示导出 de Rham 完成后的全局复形。下页再将全部分量改成同一张射影直线的正规化，曲线可取不可约。

## 一　有限多条直线保留整个有限子概形

沿 [silent-I](./silent-I.zh.md) 的 $R_d=\mathbb C[x]$、$N=10^d$、理想 $I=I_d$、根函数 $F=F_d$ 以及两份射影空间沿 $D_0=\operatorname{Spec}R_d/I$ 的并合 $T$。取整数 $M$ 使 $\mathfrak m^M\subseteq I$，且 $\mathfrak m^M\subseteq I^{d+2}$，可取 $M$ 足够大，因 $x_i^2\in I$。选有限多条过原点的不同仿射直线，方向足以插值所有 $<M$ 次齐次多项式。在 $\mathbf P^N$ 内取它们的射影闭包的约化并 $C_0$。于是 $C_0$ 在仿射图的齐次理想 $L$ 满足
$$
                        L\subset\mathfrak m^M\subseteq I .
$$

在两份上取完全相同的 $C_0$，沿 $D_0$ 并合，得 $C\subseteq T$。这在仿射图上对应
$$
   R_d\times_{R_d/I} R_d\ \twoheadrightarrow\
             (R_d/L)\times_{R_d/I}(R_d/L).
$$
曲线约化，正规化的全部支只在同一处相遇。令 $\eta_C$ 是 $\eta$ 沿该闭嵌入的拉回。仍非零，因为
$$
  (\mathcal O(D_0)/\mathbb C)\hookrightarrow H^1(C,\mathcal O_C)
$$
由两份 $C_0$ 的差短正合列给出，且 $\eta_C$ 对应根值。充分性由从 $T$ 拉回立即得到。剩下须防止降维后有新的提升。

## 二　从每条直线上恢复环境中的两份原函数

只须排除 $j=A+1\ge3$。若有提升，按 silent-V 第一节取环境环 $\mathbb C[x,y]$ 的一形式 $\omega$，这次对曲线理想 $J_C$ 有
$$
                         d\omega\in J_C^{j-2}\Omega^2 .
$$
$J_C$ 是 $\mathbb C[x,y]$ 同时向两份 $R_d/L$ 取 $y=0,g(x)$ 的核。记 $\omega_0,\omega_1$ 为向两份 $R_d$ 作同样代入所得的环境一形式。

因 $j\ge3$，$d\omega_\epsilon$ 的系数都在 $L\subseteq\mathfrak m^M$ 内，$\epsilon=0,1$。令
$$
                     h_\epsilon(x)
                  =\int_0^1 \omega_\epsilon(tx)(x)\,dt .
$$
这里将一形式在 $tx$ 的值作用于向量 $x$。普通径向收缩公式给
$$
           dh_\epsilon-\omega_\epsilon\in\mathfrak m^{M+1}\Omega^1 .
$$
每条直线上的限制更是精确原函数，因该线的径向收缩只在直线内，且线上的二形式为零。

在正规化各分量 $\mathbf P^1$ 上，$H^1(D(\mathbf P^1)/F^j)=0$。同 silent-V 的物件端比较，所给提升沿正规化取零同伦后，于交点的各支得到 $\omega$ 的原函数，模去每支独立常数。取各原函数的值在原点均为零。因此就是上述 $h_0,h_1$ 在各支的限制。沿 $\mathcal O$ 比较，这些函数在正规化差层给出的边界必须等于 $\eta_C$。与 $(0,F)$ 比较，差仅能来自 $C$ 上局部正则的一份函数和各自的常数。各支值已经调到零，故可取各常数相同并吸收。这说明 $(h_0,h_1-F)$ 在两份星形曲线的交点邻域给一份正则函数。按 $L\subset I$ 和纤维积环的定义可得
$$
                             h_1-h_0\equiv F\pmod I .
$$

## 三　跨支积分照旧

沿 $y=tg(x)$ 代入，仍有
$$
                        J_C\longrightarrow I^2[t].
$$
因为 $t=0,1$ 的两个值如今都在 $L\subseteq I^2$ 内，而所有 $t^u$、$u\ge2$ 的系数在 $I^2$ 内，由此一次项也在 $I^2$。沿 silent-V 积分，仍得 $G\equiv F\bmod I$ 且
$$
                  dG\in(I^{2j-3}+\mathfrak m^{M+1})\Omega^1
                          \subseteq I^{d+1}\Omega^1 .
$$
用该页的 $\rho_d$ 检验即矛盾。这就证明 (1)。

这里所有低阶提升都已从真实约化参数上限制，反向仅利用任一导出提升必产生普通无穷小滤过下的局部数据；没有将后者的可行性当成充分条件。由于 $C$ 是射影直线在各自一点的拓扑并合，$H^1(C^{\rm an},\mathbb C)=0$，故 silent-IV、VII 的精确负循环截断亦成立。
