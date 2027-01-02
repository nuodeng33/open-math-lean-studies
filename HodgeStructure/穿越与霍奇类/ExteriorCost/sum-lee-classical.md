# 有限秩一反常层的卷积群只能是标准特殊线性或辛型

沿 [326](./sum-lee-adjoint.md) 的假设，即 $\Sigma$ 可被一枚底点群角色分开，$P$ 没有非平凡的平移稳定子。令 $\mathfrak g$ 为卷积群的导出李代数，$V$ 为零次纤维函子给出的 $s=|\Sigma|$ 维表示。

**工作定理。**
$$
       [G^\circ,G^\circ]=\mathrm{SL}(V)\quad\text{或}\quad
                       \mathrm{Sp}(V,\omega)
$$
后一种 $\omega$ 来自 326 第三节的实际反射配对。不要求各分歧值的一切有序差可分开，甚至可有大量加法关系。

使用 [Etingof 的根系与 minuscule 权讲义，§30](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=158) 的通常分类。326 已得 $\mathfrak g$ 单，$V$ 为 minuscule 不可约表示。又 $h(V)=1$，故按 [325](./sum-lee-adams.md)
$$
                       h(\mathfrak g)
                =\frac{\operatorname{tr}_{\mathfrak g}(H^2)}
                              {\operatorname{tr}_V(H^2)} .
\tag{1}
$$
右边必须大于等于 326 式 (2) 的固定向量数。$\operatorname{Ad}(g)$ 在 $\mathfrak g$ 上的外自同构类型只可能保表示的最高权。确实 $g$ 在 $V$ 里实现该自同构的交织，先复合一个内自同构使作用保正根及简单根集合，再看 Dynkin 图即知。

## 一　特殊线性型

若 $\mathfrak g=\mathfrak{sl}_n$，$V$ 是标准的第 $j$ 外幂，取对偶后可设 $1\le j\le n/2$。$j=1$ 已是结论。否则取 $H=\mathrm{diag}(1,-1,0,\dots)$。伴随的平方迹为 $4n$，外幂的为 $2\binom{n-2}{j-1}$，因为恰选首两位之一才贡献。故
$$
              h(\mathfrak g)=\frac{2n}{\binom{n-2}{j-1}}
                           \le\frac{2n}{n-2}.
$$
若 $j<n/2$，图翻转把该表示变成不同的对偶，故不能发生。内自同构给 $h(\mathfrak g)\ge n-1$，与 $n\ge5$ 矛盾。若 $j=n/2$，$n=4$ 时第二外幂带对称非退化楔配对，由 326 第三节排除。$n=6$ 时 (1) 右边等于二，严格小于 326 的三维下界。偶数 $n\ge8$ 时 $2n/(n-2)< n/2$，同样排除。

## 二　正交、旋量及辛型

标准正交模由 326 第三节排除，辛型的 minuscule 模只有标准模。其余考察 $B_l$ 旋量与 $D_l$ 半旋量。低阶偶然同构已包括在所列其他型中，$B_2$ 即辛四维，$D_4$ 三种模均可经图自同构化为标准正交。

取标准根坐标 $H=e_1$。旋量权为全体坐标 $\pm1/2$，半旋量固定负号数奇偶，故 (1) 分母为表示维数的四分之一。根 $\pm e_i\pm e_j$ 在第一坐标平方和为 $4(l-1)$，$B_l$ 另添两枚短根。得到
$$
      B_l:\quad h(\mathfrak g)=\frac{16l-8}{2^l},\qquad
      D_l:\quad h(\mathfrak g)=\frac{16(l-1)}{2^{l-1}} .
$$
这里 $B_l$ 无图自同构；$D_l$ 的 $l\ge5$ 时非平凡图自同构交换两半旋量，仍只容内自同构。所以两式必须至少 $l$。分别从 $l=4$ 和 $l=5$ 起已不可能。

$B_3$ 的八维旋量是正交型。可在 $\Lambda^\bullet\mathbf C^3$ 上直接验：首变量次数为 $i$ 时以
$$
              (-1)^{i(i+1)/2}\,[x\wedge y]_{\rm top}
$$
作配对。它对称非退化，外乘、内缩及奇偶号三种 Clifford 生成元均斜伴随，由增减一位的符号和楔积导子公式直接可见。故它们的交换子给出的旋量作用保持该型。由 326 排除。

## 三　例外型

只余 $E_6$ 的两个二十七维或 $E_7$ 的五十六维 minuscule 模。$E_6$ 翻图交换两模，$E_7$ 无图自同构，故仍须内自同构的秩下界。取根长平方二，$H$ 为一枚根。设秩为 $l$、根数为 $u$，删去 minuscule 节点后的根数为 $v$。则
$$
          \operatorname{tr}_{\mathfrak g}H^2=\frac{4u}{l},\qquad
          \operatorname{tr}_V H^2=\dim V\,\frac{u-v}{u}.
$$
首式由全部根外积和在反射表示上为标量，取迹即得。第二式因全部权成一轨、重数一，逐权对所有根配对平方求和，恰有 $v$ 个零，其余皆一。反过来逐根平均即得。

$E_6$ 的 $(l,u,v)=(6,72,40)$，删点后为 $D_5$；$E_7$ 的为 $(7,126,72)$，删点后为 $E_6$。故两种 $h(\mathfrak g)$ 分别是 $48/12=4$、$72/24=3$，均小于所需的秩。分类完成。
