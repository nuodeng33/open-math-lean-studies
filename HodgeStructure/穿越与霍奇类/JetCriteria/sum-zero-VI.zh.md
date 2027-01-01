# 求和纤维（六）任意有限平展覆盖的精确低次字符表

**工作手证，待复核。** 接 [V](./sum-zero-V.zh.md)。本页从任意覆盖的有限置换表示计算低次每一枚单值角色的出现重数。先用 V 的局部系统范围 $0\le j\le r-2q$，再用反常层扩大到
$$
                         0\le j<r-q .                                 \tag{1}
$$
不要求每槽的覆盖相同。$\dim X=n$，$q=\dim A$，$r>q$，$f=\sum a_i:X^r\longrightarrow A$，$\pi:Y\to X^r$ 为有限平展覆盖，$g=f\pi$。所有直像取复系数。

## 一　有限个可选字符

令 $\Gamma=\pi_1(X)$，$\Lambda=\pi_1(A)$，$a_*:\Gamma\twoheadrightarrow\Lambda$。取覆盖的有限置换表示在复数上的实际分解
$$
              \pi_*\mathbb C_Y=\bigoplus_\nu
                  c_\nu\, V_{\nu1}\boxtimes\cdots\boxtimes V_{\nu r}.
$$
每个 $V_{\nu i}$ 为 $\Gamma$ 的一个有限单值不可约表示对应的局部系统。这由把有限表示通过各因子像的有限直积来写得到。覆盖可不连通。

给定角色 $\chi:\Lambda\to\mathbb C^\times$，令
$$
 P_\chi(t)=\sum_\nu c_\nu\prod_{i=1}^r
       \left(\sum_{b\ge0}\dim H^b(X,V_{\nu i}\otimes a^*\mathbb C_{\chi^{-1}})t^b\right).
$$
写 $\mu_\chi$ 为对各个 $\nu$，数出满足 $V_{\nu i}=a^*\mathbb C_\chi$ 的位置数后取最大。仅有限个 $\chi$ 有 $\mu_\chi>0$，均为有限阶。记该集合为 $T$。Künneth 给出
$$
      [t^b]P_\chi(t)=\dim H^b(Y,g^*\mathbb C_{\chi^{-1}}),\qquad
                       t^{r-\mu_\chi}\mid P_\chi(t).                      \tag{2}
$$
因为每个不符的位置均无零次上同调。

## 二　局部常值的精度

用光滑射影源到阿贝尔簇的分解定理写
$$
                  Rg_*\mathbb C_Y\simeq\bigoplus_\lambda
                                             P_\lambda[-d_\lambda]
$$
其中 $P_\lambda$ 为简单复反常层。在 V 的次数范围内，可直接从 V 的局部常值性及上述半单分解得到 $R^j g_*$ 为半单局部系统。具体说，每个反常项的每一普通上同调在这个范围内都是局部系统的直和因子。在某个通常次数上贡献非零局部系统的简单项须有全支撑，且只能贡献在其一般点的唯一非零次数 $-q$，故本身就是不可约局部系统移 $q$。复阿贝尔群表示的不可约局部系统秩一。

为取得 (1) 更大的范围，采用平行分支 [sum-perverse](../ExteriorCost/sum-perverse.md) 的检验，说明所需的是避开**任意有限**个角色。若一份 $P_\lambda$ 不是秩一局部系统移 $q$，则由 [Schnell 推论 7.5、定理 7.6](https://www.numdam.org/item/10.1007/s10240-014-0061-x.pdf#page=12)，可取 $\chi\notin T$ 使
$$
        \mathbb H^v(A,P_\lambda\otimes\mathbb C_{\chi^{-1}})\ne0
                               \quad\text{于某个 }v\le0.
$$
正 Euler 数时取一般扭，$v=0$。零 Euler 数时从正维商 $b:A\to A'$ 的正 Euler 数简单项经连通纤维拉回再扭，消去原扭并从 $A'$ 取一般扭即可。普通导出拉回时须再移 $u=\dim\ker b$，由一般光滑支撑处的反常次数也可核对。$R^j b_*\mathbb C$ 常值，由一般扭的消失即得 $v=-u$。商若零维正是已排除的局部系统情形。

由 (2)，$d_\lambda+v\ge r$，所以 $d_\lambda\ge r$。$P_\lambda$ 的普通上同调最低不小于 $-q$，故在 (1) 范围内没有这类项。于是 (1) 的整个低截断分裂成局部系统的直和，放在各自的普通次数上。

## 三　完整的出现重数

任意 $j<r-q$ 及任意 $\chi$，记 $m_j(\chi)$ 为 $R^j g_*\mathbb C_Y$ 中 $\mathbb C_\chi$ 的重数。则
$$
               \boxed{\quad m_j(\chi)=
                        [t^j]\frac{P_\chi(t)}{(1+t)^{2q}} .\quad}       \tag{3}
$$
事实上扭以 $\chi^{-1}$ 后，其余角色在 $A$ 上的上同调全零，因环面上一枚非平凡角色已经在某个圆周方向上无同调。常值角色贡献的 Poincaré 多项式是 $(1+t)^{2q}$。分解中普通次数 $\ge r-q$ 的部分在总次数 $<r-q$ 没有贡献，故 (2) 给出上述整式的截断除法。特别
$$
                    m_j(\chi)=0\quad(j<r-\mu_\chi).
$$
因 $j<r-q$，可见的角色必须在某个外积成分中占据至少 $q+1$ 枚**完全相同**的位置。所有这些直像均有有限单值。各 $\chi$ 在所有低次上的重数由有限表 (3) 唯一恢复，不依赖于改换到哪个光滑参数点。

若 $0\le j=r-\mu_\chi<r-q$，则
$$
       m_j(\chi)=\sum_{\nu\text{ 达到 }\mu_\chi}
                    c_\nu \prod_{i:V_{\nu i}\ne a^*\mathbb C_\chi}
                 h^1(X,V_{\nu i}\otimes a^*\mathbb C_{\chi^{-1}}),
$$
因为只有其余位置全取一次才可达到，且更低项为零。

例如 $X$ 是属 $q\ge2$ 的曲线，取阶 $e>1$ 的 $\Lambda$ 角色 $\chi$，取 $q<a\le r$。仅对最前 $a$ 个位置作求和再用这枚角色，得到次数 $e$ 的连通循环平展盖。对每个 $1\le h<e$，$\chi^h$ 恰有一份外积成分达到 $\mu_{\chi^h}=a$，余下 $r-a$ 槽均平凡。因此新角色 $\chi^h$ 的首次贡献在 $j=r-a$，
$$
                           m_{r-a}(\chi^h)=(2q-2)^{r-a}.
$$
因为曲线上一枚非平凡角色的一次群维数为 $2q-2$。这是真实有限覆盖上首次次数的取等，$a=r$ 时在零次已出现。

## 四　局部系统范围增大时的精确边界

[平行分支 normal 249](../PeriodTest/249-abelian-sum.md) 第二节给出了以各商上一般扭的最低次数提高临界点的证明。按其记号，令 $L$ 为所有外积成分、各正维商及平移角色上的式 (5) 的最小值，允许 $+\infty$。则本页 (3) 在 $0\le j<L$ 仍成立，证明完全相同。但当 $j\ge r$，能出现的角色不再限于 $T$。更精确地，记 $\lambda_\chi$ 为 $P_\chi$ 的最低次数，零多项式取 $+\infty$。则

* $\chi$ 在 $j<L$ 中出现，当且仅当 $\lambda_\chi<L$，首次恰在 $\lambda_\chi$，重数为 $P_\chi$ 首项系数。
* 若只问低次何时不再**全局常值**，在 $j<L$ 范围内的首次恰为所有非平凡 $\chi$ 的 $\lambda_\chi$ 最小值，前提是这个最小值小于 $L$。

这是因为除式的常数项是一。若已知满射 $a_*$，常系数情形 $\chi\ne1$ 时
$$
            \lambda_\chi=r\cdot\min\{b:H^b(X,a^*\mathbb C_{\chi^{-1}})\ne0\}.
$$
若允许有额外有限覆盖，则应用式 (2) 的全部 $V_{\nu i}$。

取一条属 $g_0\ge2$ 的光滑超椭圆曲线 $C$，超椭圆对合 $\iota$，一条椭圆曲线 $E$ 及其非零二挠平移 $\tau$，令
$$
                    X=(C\times E)/\langle(\iota,\tau)\rangle,
                       \qquad A=E/\langle\tau\rangle .
$$
这是无固定点的商。到 $A$ 的映射是纤维为 $C$ 的光滑射影族，平展换底到 $E$ 后平凡。一次有理上同调取不变只剩椭圆因子，故 $\dim\operatorname{Alb}(X)=1$。底的基本群由连通纤维情形的同伦正合列知映满，因此 $A$ 本身是 $X$ 的阿尔巴内塞簇，差一份原点选择。

取 $E\to A$ 的符号角色 $\chi$。平移不改变 $E$ 的上同调，$\iota$ 在曲线一次上取负，其余两次取正。故扭转后的 $X$ 上同调恰为 $H^1(C)\otimes H^*(E)$，保留原次数。除平凡角色与 $\chi$ 外其余扭在 $E$ 上非平凡，故全部消失。由于求和映射处处光滑，(3) 可以用到所有次数，给出
$$
                 \sum_j m_j(\chi)t^j=(2g_0t)^r(1+t)^{2r-2}.
$$
于是连**未加覆盖**的求和映射，也可在局部系统一直存在时恰从第 $r$ 次开始失去全局常值性，重数为 $(2g_0)^r$。
