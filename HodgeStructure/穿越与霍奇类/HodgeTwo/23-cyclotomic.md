# 23　以自同构图读出实分圆子域，含二十三阶例子

设 $X$ 为 $K3^{[2]}$ 型复射影四维簇，$g$ 为一枚代数自同构。设 $g^*\sigma=\zeta \sigma$，其中 $\sigma$ 为非零全纯二式，$\zeta$ 是阶 $n\ge3$ 的单位根。写 $\mathbb K=\mathbb Q(\zeta+\zeta^{-1})$。若每个自伴超越霍奇自同态在 $\sigma$ 上的特征值都在 $\mathbb K$ 中，则
$$
               \boxed{\operatorname{cl}:\mathrm{CH}^2(X)
                        \longrightarrow \operatorname{Hdg}^4_\mathbb Z(X)
                         \text{ 满射。}}
$$
这里不要求 $\mathbb K=\mathbb Q$，也不限制除子格的模二型。结论也适用于任何单独一枚整霍奇类，只需 [22](./22-integrality.md) 定义的 $A_K$ 的特征值属于 $\mathbb K$。

## 1　图上的整虚类

用 [19](./19-kernel.md) 的 Markman 秩二反身核。对任意自同构 $f$，有整代数类
$$
                 B_f=\frac C2+D_f^*q^{-1}_{12},\qquad
                 D_f:x\longmapsto (x,f(x)).
\tag{1}
$$
即使 $C/2$ 或第二项单独没有给出整代数代表，右边的和仍然有。证明须跟踪根的障碍。

秩二扭曲反身层可以在一份 $\mu_2$ gerbe 上取成权一且行列式平凡。具体地，在局部取反身行列式的标架，交集上将粘合映射除以其行列式的平方根。可细化覆盖，三重交上的剩余常数为 $\mu_2$。此 gerbe 的有限类在对角外就是射影丛的 $\mathrm{SL}_2$ 障碍。
由 19 第三节和去掉复余维四的对角不改变二次有限上同调，它在整个 $X\times X$ 中恰为 $\delta_1+\delta_2\bmod2$。因此沿 $D_f$ 拉回的类为零，因为每个整格等距的模二作用都固定唯一的非零根基向量 $\bar\delta$。有限系数比较给出相同的代数结论。

说明代数化步骤。由有限系数比较可先取与此解析 gerbe 对应的代数 $\mu_2$ gerbe。取一份权一代数向量丛 $P$，其存在性用 [Gabber 定理](https://www.math.columbia.edu/~dejong/papers/2-gabber.pdf) 处理对应的 Brauer 类并拉回到选定带状表示。把解析核张以 $P^\vee$ 后下降，得到射影乘积上的一份普通凝聚层，带 $\mathcal End(P)$ 的右模作用。GAGA 使该层和模作用都代数化。按 Morita 等价恢复代数核，行列式的平凡化也随权零下降和 GAGA 代数化。由光滑性及同权丛的高扭评价，该层可用有限条同权向量丛消解。

现在取图上的**导出**拉回，并选平凡化拉回后的 $\mu_2$ gerbe，得到普通代数 K 类 $V_f$，秩二，行列式平凡。由于一开始在完整乘积上取了消解，此处允许自同构有固定点，也允许 $f$ 为恒等映射。由 [21](./21-one.md) 确定的 $\rho=-1$，
$$
      c_2(V_f)=-\kappa_2(V_f)
              =-D_f^*\kappa_2(X\times X)=B_f.
$$
等式先在有理上同调中计算，整代表为 $c_2(V_f)$。整上同调无挠，故没有遗漏挠误差。

## 2　积分后只有一个标量余项

由四次交数，
$$
 A_{B_f}=(5+\operatorname{tr}(f^*|L_\mathbb Q))I_T
                +f^*|_T+(f^*)^{-1}|_T .
\tag{2}
$$
确实 $C/2$ 给标量五。收缩 $\sum q^{ij} e_i f^*e_j$ 的两枚内部输入给迹，另两种配对给 $f^*$ 与其交型伴随，后者为逆。

给定整霍奇四次类 $K$，设 $A_K$ 在 $\sigma$ 上的特征值 $\xi$ 属于 $\mathbb K$。由 [22](./22-integrality.md) 它是代数整数。实分圆子域的整数环为 $\mathbb Z[\zeta+\zeta^{-1}]$，参见 [Moorhouse 的分圆整数讲义](https://www.ericmoorhouse.org/handouts/cyclotomic_fields.pdf#page=30)。也可从整环 $\mathbb Z[\zeta]$ 出发，按 $\zeta^2-(\zeta+\zeta^{-1})\zeta+1=0$ 把任一整元写成 $a+b\zeta$，其中 $a,b$ 均为 $\zeta+\zeta^{-1}$ 的整系数多项式值。若整元为实数则 $b=0$。

因此有整数 $a_0,a_j$ 使
$$
            \xi=a_0+\sum_{j\ge1}a_j(\zeta^j+\zeta^{-j})
$$
为有限和，逐次使用带首项系数一的递推 $s_{j+1}=s_1s_j-s_{j-1}$ 即可。故 $K-\sum_{j\ge1} a_j B_{g^j}$ 的算子在 $\sigma$ 上只给一个有理标量。由在周期线上读值的单射性，这个算子本身就是标量。按 22 第三节处理它即可得到 $K$ 的整代数实现。

## 3　二十三阶的具体整基

[Boissière–Camere–Mongardi–Sarti 的定理 1.1 及第 3、6 节](https://arxiv.org/pdf/1407.1814#page=1) 给出具有非辛二十三阶自同构 $g$ 的 $K3^{[2]}$ 型四维簇，$\mathrm{NS}(X)=\mathbb Z h$，$h$ 丰沛、平方四十六。此时 $\mathrm{rk}\,T=22$。周期线上的特征值是本原二十三次根，因此 $\mathbb Q[g^*|_T]\cong\mathbb Q(\zeta_{23})$ 已有二十二维。按 22 第二节，完整有理霍奇自同态代数也嵌入 $\mathbb C$，故为数域，其次数不超过 $\dim_{\mathbb Q}T=22$。二者相等，自伴部分恰为十一维实子域。

模二时不动子空间只有一维。因为在有理数上特征多项式为 $(x-1)\Phi_{23}(x)$，而 $\Phi_{23}(1)=23$ 为奇。故 $\bar h$ 为唯一的非零根基向量，$h$ 可除度二。按上面的构造，四次整霍奇格的一份整基为
$$
                  h^2,\quad s_h,\quad B_{g},B_{g^2},\ldots,B_{g^{10}} .
$$
确实 $1,\zeta^j+\zeta^{-j}$（$1\le j\le10$）是实分圆整数的一组基，因为它们与前十一次幂基由首项系数一的整数三角阵相联。故十份 $B$ 先把非标量读数精确补齐。标量余项由 01 的格公式只剩 $h^2$ 与 $s_h$，因为 $y_h(kh)=\binom{k}{2}h^2$。两者有理独立。由 [20](./20-odd-curve.md) 及本篇，十二枚基向量全部整代数。

这给出超越霍奇自同态明显大于标量情形的整结论。它没有处理实乘法方向不能由自同构的对称和生成的情形。
