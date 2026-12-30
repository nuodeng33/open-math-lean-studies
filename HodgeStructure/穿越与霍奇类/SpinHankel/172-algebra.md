# 172　从有限矩秩直接得到射影族内的有限代数

沿用[171](./171-table.md)的记号。只假设在 $x_0=1$ 图中，$\operatorname{rank}_K\mathcal H=r<\infty$。设
$$
   I=\{f\in B[z]: T(fg)=0\ \text{对任意 }g\in B[z]\},\qquad
   C=B[z]/I .
$$
这里 $B[z]=B[z_1,\ldots,z_b]$。由定义 I 是理想，T 下降到 C。

## 一　有限性并不限于泛点

取 r 个单项式 $z^{\nu_j}$，其对应列在 K 上线性无关，并张成全列空间。则
$$
           C\longrightarrow B^r,\qquad
          \bar f\longmapsto\bigl(T(fz^{\nu_j})\bigr)_j            \tag{1}
$$
单射。因为任一列都是这些列在 K 上的线性组合，故右侧为零给出对每个 g 的 $T(fg)=0$。反过来这些单项式在 $C_K$ 中线性无关。于是 C 是无挠的有限 B 模，秩为 r。这一步使用 B 为 Noether 环。其泛纤维是带有非退化配对
$$
                           (f,g)\longmapsto T_K(fg)
$$
的有限维交换代数。**没有**由此推出它约化。例如对 $K[\epsilon]/(\epsilon^2)$ 取 $\epsilon$ 系数也给非退化配对。

(1) 还证明了形成 I 与任意底环局部化交换。只需将有限个泛点列上的核局部化。

## 二　满足所有环境方程

取 $\mathcal X$ 在此仿射图中的任何方程 F。对 $g\in B[z]$，把 Fg 在 $V_n^\pm$ 上作用，得到零映射，因为两份层都在 $X_n$ 上。故 $T(Fg)$ 模每个 $t^{n+1}$ 都为零。B 是 t 进分离的，因而 $F\in I$。于是 $\operatorname{Spec} C$ 是 $\mathcal X$ 在此图中的闭子概形。

对 $x_i=1$ 的其它图相同操作。在两个投影图的交上，所有余坐标按同一个可逆函数缩放，原矩的变换由[171](./171-table.md)的线扭给出对应的齐次幂。换言之在两张图上取到的是同一个线性泛函，秩也相同。由上节的局部化相容性，所得有限代数及其闭嵌入自动粘合。

故得到
$$
        \mathcal D\ \longrightarrow\ \mathbb P^m_R
$$
有限，且 $\mathcal D$ 在投影定义域内是 $\mathcal X$ 的闭子概形。它对 R 适当，$\mathcal X/R$ 分离，因此复合浸入 $\mathcal D\to\mathcal X$ 也适当，从而是闭浸入。这里没有对 $\mathcal X$ 本身与投影中心的交施加条件。

## 三　保留每一个水平分支

令 $\mathcal D_i$ 为 $\mathcal D$ 的不同不可约分量，取约化结构。C 对 B 无挠，故 B 的每个非零元在 C 上都不是零因子。每个极小素理想是伴随素理想，因而收缩为零。故各分量都有限满射到 $\mathbb P^m_R$，在 R 上平坦。设其泛点次数为 $d_i$，则
$$
              \sum_i d_i=\dim_K(C_K)_{\mathrm{red}}\le r .
$$
又因为极化 H 正是投影极化的拉回，$d_i$ 就是 $\mathcal D_i$ 在相对一般纤维中的 H 次数。它的中央纤维每个不可约分量都支配 $\mathbb P^m_{\mathbb C}$。可在任一图中用整扩张 B 到 $\mathcal D_i$ 的坐标整环验证。t 的极小上素理想高度一，而 B 正规，下降定理令其收缩高度也至多一，故只能收缩到 $(t)$。

[173](./173-idempotents.md)将在基底中央纤维的几何泛点上检查支撑与重数。由上段，这已足够检验每个 $\mathcal D_i$ 的整个中央支撑。
