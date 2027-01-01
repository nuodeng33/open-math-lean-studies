# 281　第二组含辛横截变换时，一枚动点生成正交群

工作手证。将 [274](./274-cross-reflections.md) 的 $W$ 固定为 [275](./275-braid-product.md) 的去常值换位系，$d\ge2$。现在 $V$ 改有非退化交错型，第二组小圈的作用为辛横截变换
$$
                 A_j=1-b_j\mu_j,\qquad \mu_j(b_j)=0 ,
$$
$\mu_j$ 是 $b_j$ 的交错对偶的非零倍数，各 $b_j$ 非零、张成 $V$，按交错配对非零连边的图连通。$A_j$ 的有序乘积仍为一。采用 274 的交叉张量局部系统 $\mathcal E$，这次
$$
                 M=H^1(\mathbb P^1,j_{0*}\mathcal E)
$$
带有**对称**非退化配对 $Q$。

**结论。** 只允许第一组任意一枚指定点独立移动时，稳定子的单值闭包含 $\mathrm{SO}(M,Q)$。对完整单点运动稳定子，闭包为 $\mathrm O(M,Q)$；若再有限换底，只对单位连通分支作保证。第二组有 $s$ 个标记，曲线覆盖源的亏格为 $g$，则
$$
                \dim M=2g\dim V+(d-1)s.                                \tag{1}
$$
此式在 274 的两组均为反射、第一组同为覆盖换位时也成立。

## 一　全部交叉扭转现在成为反射

仍用 274 的表、方向 $v_{ij}$ 和泛函 $\phi_{ij}$。第二节的共同核论证完全相同。第三节的 (2) 对 $A_j$ 不要求平方为一，因 $A$ 和 $S$ 交换，且 $Sc=-c$，仍有
$$
 \begin{aligned}
    (1-S)(c+Se)+SAc-c &=(1-A)c-(1-S)e,\\
    (1-A)(c+Se)+SAe-e &=(1-A)c-(1-S)e .
 \end{aligned}
$$
新弧系里以 $w=a_i\otimes b_j$ 为两个端点的表仍为一枚合法上链，理由是 $w+Sw=0$ 且 $w\in\operatorname{im}(1-A)$。回到原表，中间小圈处仍为 $(1-R_k)w$。

于是每枚可用变换为 $1+v_{ij}\phi_{ij}$，这次
$$
 \begin{aligned}
     \phi_{ij}(v_{ij})&=-2,\\
     \phi_{ij}(v_{il})&=
      \begin{cases}-\mu_j(b_l)&j<l,\\\mu_j(b_l)&j>l,\end{cases}\\
     \phi_{ij}(v_{kj})&=-\lambda_i(a_k)\qquad(i\ne k).
 \end{aligned}                                                        \tag{2}
$$
同列的额外项原本乘 $\mu_j(b_j)$，现在已经为零。它们全部保持 $Q$，因而为正交反射，$Q(v,v)\ne0$ 且 $\phi=-2Q(v,-)/Q(v,v)$。由共同核与 (2)，全部法向量张成，非零配对图连通。

第零次与二次全零，和 [276](./276-pencils.md) 的论证相同。由欧拉数，若第一组有 $r$ 个分歧值，
$$
  -\dim M=2(d-1)\dim V-r\dim V-s(d-1),
$$
因为两类小圈的 $1-R$ 秩依次为 $\dim V,d-1$。代入 $r=2g+2d-2$ 得 (1)。

## 二　两枚相等换位给出退化平面，反射群不是有限群

先在 266 的成对标准弧系中计算。可取 $i<k$ 具有相同换位，配对及法向量的标号统一为 $a_i=a_k,\lambda_i=\lambda_k$。固定第二组任意 $j$，令
$$
                 u=v_{ij},\qquad v=v_{kj}.
$$
由 (2)，$\phi_{ij}(v)=\phi_{kj}(u)=-2$，所以
$$
                     Q(u,u)=Q(u,v)=Q(v,v)=t\ne0 .
$$
且 $w=u-v$ 非零。取与 $j$ 配对非零的另一枚 $l$。若 $j<l$，则 $\phi_{il}(u)=\mu_l(b_j)$ 而 $\phi_{il}(v)=0$。若 $l<j$，前者为 $-\mu_l(b_j)$，后者为 $-2\mu_l(b_j)$。后一数来自 $h_l$ 对应的中间项，$g_i$ 在 $g_k$ 之前，没有起点项。因此 $w\ne0$，并且 $Q(w,w)=Q(w,u)=0$。

把 $a\wedge b$ 记为算子 $z\mapsto Q(a,z)b-Q(b,z)a$。令 $T=u\wedge w$，则 $T^2z=-tQ(w,z)w,\ T^3=0$。相应两枚反射按此顺序相乘，
$$
                 s_u s_v=1+2T/t+2T^2/t^2 .
$$
式子可将 $v=u-w$ 代入反射公式直接核对。取全部整数幂可见 Zariski 闭包包含单参数群 $\exp(cT)$，故其李代数 $\mathfrak g$ 含 $T$。

## 三　从一张非退化三维子空间传到全部位置

取一枚原有反射法向量 $x$ 使 $Q(w,x)\ne0$，存在性由张成性。则 $D=\langle u,w,x\rangle$ 非退化，行列式为 $-tQ(w,x)^2$。将 $T$ 经 $s_x$ 共轭后相减得
$$
             \operatorname{Ad}(s_x)T-T
                          =-2x\wedge Tx/Q(x,x).
$$
再取 $[T,x\wedge Tx]=x\wedge T^2x$，便得 $x\wedge w$ 及 $x\wedge u$ 都在 $\mathfrak g$，所以 $\bigwedge^2D\subset\mathfrak g$。

若 $\bigwedge^2D'\subset\mathfrak g$ 且 $D'\supset D$，可沿任何仍未加入且不垂直于 $D'$ 的法向量 $z$ 加一步。取 $y\in D'\cap z^\perp$ 且 $Q(y,y)\ne0$，因为在非退化三维 $D$ 中仅加一个线性条件，留下的至少二维空间不可能全迷向。取 $b\in D'$ 满足 $Q(z,b)\ne0$。将 $b\wedge y$ 经 $s_z$ 共轭相减得 $z\wedge y$。再用
$$
           [z\wedge y,y\wedge c]
                        =-Q(y,y)z\wedge c + Q(y,c)z\wedge y
                      \qquad(c\in D')
$$
得 $z\wedge D'$。这一归纳不要求每一份中间空间都非退化。沿原连通图加满所有法向量，得到 $\mathfrak g=\mathfrak{so}(M,Q)$。

## 四　单点运动与覆盖曲线的旧辛群

由 274 末节的正规性，仅动任一枚指定点的子群，已经包含某枚交叉反射 $s_z$ 在全稳定子下的正规闭包。该闭包在整体 Zariski 闭包内正规。对任意 $a\in z^\perp$，将 $s_z$ 沿 $z\wedge a$ 对应的一参数局部路径共轭，再乘 $s_z$，微分给 $2z\wedge a$ 在该正规闭包的李代数内。二者括号得任意 $a\wedge b$，其中 $a,b\in z^\perp$，因为 $Q(z,z)\ne0$。故正规闭包仍含整个特殊正交群，且因含反射，也含完整正交群。此处没有用 $\mathfrak{so}_4$ 的单性。

这些交叉反射在 $H^1(B)$ 上平凡，故和 275 第二节完全相同，联合单值的单位连通分支为
$$
                  \mathrm{SO}(M,Q)\times\mathrm{Sp}(H^1(B)).
$$
不取有限换底的标记单点运动稳定子在第一项上还有反射。对实际覆盖参数，有限换底与原来相同，不能从反射的存在就要求每个有限指数子群仍包含反射。
