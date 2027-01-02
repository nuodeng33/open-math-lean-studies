# 椭圆卷积的一般秩由二阶迹精确控制

以下用 [314](./sum-lee-pencils.md) 的全扭集中、半单反常卷积范畴。可以在其中只取一枚对象生成的张量子范畴。令 $G$ 为相应复约化代数群，允许不连通，纤维函子是普通上同调零次。对任一对象 $V$，用
$$
                   h(V)=\text{作为反常层的一般秩}
$$
与表示维数 $\dim V$ 区分。前者是一般位置的局部系统秩，后者是反常 Euler 数。本页把 $h$ 线性延至复化表示环。

**工作定理。** 若 $G^\circ$ 的导出李代数 $\mathfrak g$ 单，$V$ 是一份对 $G^\circ$ 不可约、对 $\mathfrak g$ 非平凡的表示。对任一在连通中心上平凡的 $G$ 表示 $W$，有
$$
              \boxed{\quad h(W)=h(V)\,
                    \frac{\operatorname{tr}_W(H^2)}
                         {\operatorname{tr}_V(H^2)}
                      \quad}
\tag{1}
$$
其中 $H\in\mathfrak g$ 可任取使分母非零的元。特别可取根对应的一份非零余根。这个结论不需要假设 $G$ 的最大环面在 Abel 和底上有几何标架。

## 一　幂运算的次数恰为二

由 314，$h$ 是表示环在维数点的导子：
$$
                h(RS)=h(R)\dim S+\dim R\,h(S).
$$
还有
$$
                            h(\psi^l R)=l^2 h(R)\quad(l\ge1),
\tag{2}
$$
$\psi^l$ 为 Adams 运算。确实将 $R^{\otimes l}$ 按一枚 $l$ 长圈的各特征值加权得 $\psi^l R$。在表示一侧，其特征标正是 $g\mapsto\operatorname{tr}_R(g^l)$，在任意一组基中沿该圈收缩即见。于反常层一侧，取每一份茎的交替迹，长圈只留全部位置相等处，按底乘 $l$ 推前，所留的是单槽的茎超迹，详见 314 第三节或平行 K3 第 188 页第四节。一般值取到 $l^2$ 个原像，故一般的负 Euler 数正是 (2)。直和与线性延拓相容。

## 二　只看连通部分

若虚特征标在 $G^\circ$ 上为零，则 $h$ 亦为零。因为 $N=|G/G^\circ|$ 时 $\psi^N$ 将这样的特征标变成零，使用 (2) 即可。连通部分的复化表示环中，受有限分量群作用不变的部分恰是全群特征标限制的像。确实逐个表示从 $G^\circ$ 诱导到 $G$ 再限制，得分量群的共轭和，除以 $N$ 即得平均。因此 $h$ 可视作这个不变环上的导子，仍满足 (2)。

在 $G^\circ$ 取极大环面 $T$，其字符群记为 $L$。上述不变环即是
$$
                        R=\mathbf C[L]^\Omega ,
$$
其中 $\Omega$ 是对 $T$ 的正规化群给出的有限作用，含 Weyl 群。这里用连通约化群的通常特征标定理，即 Weyl 角色由最高权轨道和作三角变换，故张满全部 Weyl 不变量；各分量都能选一枚正规化 $T$ 的代表，因极大环面共轭。

## 三　不作任意阶的泰勒假设

在群代数 $\mathbf C[L]$ 中记单位点理想为 $\mathfrak n$，$\mathfrak m=\mathfrak n\cap R$。对充分大的 $D$，
$$
                       \mathfrak n^D\cap R\subseteq\mathfrak m^2 .
$$
取 $L$ 的一组基。每个基字符减一满足以其 $\Omega$ 轨道为根的首一多项式，除首项外系数都在 $\mathfrak m$ 内。因此这些元素的某个统一次幂全在 $\mathfrak m\mathbf C[L]$，而它们生成 $\mathfrak n$。取大 $D$ 使 $\mathfrak n^D\subseteq\mathfrak m^2\mathbf C[L]$，再取有限平均得所述包含。故 $h$ 只需读出模 $\mathfrak n^D$ 的项。

在这一有限截断中取各基字符的形式对数为变量，正反变换都是有限截断。$h$ 因此只看至多 $D-1$ 阶多项式里的二次齐次项。确实幂运算将各对数坐标乘 $l$，而 (2) 要求所得值为 $l^2$ 倍。对不变量的任一展开，其各次齐次项仍不变，且由有限平均可各自取回 $R$。所以除二次外全部消失。

对 $W$ 和 $\operatorname{End}V$，连通中心在两者上均平凡。各自特征标展开的二次项是 $\tfrac12\operatorname{tr}(H^2)$，只看 $\mathfrak g$ 的 Cartan 坐标。单李代数的不变对称双线性型彼此成比例，由伴随表示不可约及 Killing 型非退化即得。又
$$
        \operatorname{tr}_{\operatorname{End}V}(H^2)
              =2\dim V\,\operatorname{tr}_V(H^2),\qquad
            h(\operatorname{End}V)=2\dim V\,h(V).
$$
第一式用 $\operatorname{tr}_V H=0$，第二式用卷积对偶保一般秩。故得 (1)。
