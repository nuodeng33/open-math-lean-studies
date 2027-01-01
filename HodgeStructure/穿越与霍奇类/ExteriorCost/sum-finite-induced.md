# 诱导一维字符的行列式支撑。允许无分歧字符与正亏格中间底

令 $\pi:C\to E$ 为任意有限 Galois 盖，$G$ 可非交换。取 [293](./sum-finite-primitive.md) 的 $R_C$，称这份相对投影的像为 $M$。沿用 [296](./sum-finite-convolution.md) 的卷积范畴。系数可取 $\mathbf C$。当 $C$ 为椭圆曲线时 $M=0$。其余情形由 293 取 $W=C^k$ 测试对角，
$$
          \operatorname{Sym}^{2g(C)-1}_\star M=0.
$$
$G$ 保持 $M$，因沿最大平展中间层的分解每个 $g\in G$ 诱导其上一枚平移，故 $R_C$ 与 $g$ 交换。按左作用或换为逆的拉回统一读所有表示。

取任一子群 $H\le G$，任一一维字符 $\chi$。写
$$
           C\to B=C/H\xrightarrow{\phi}E,\qquad
               M_\chi=\operatorname{Hom}_H(\chi,M).
$$
这里是取 $H$ 的相应平均幂等。令 $\Sigma$ 是在 $C\to B$ 的惯性上 $\chi$ 非平凡的分歧值集合。记 $b=g(B)\ge1$，$s=|\Sigma|$，令
$$
                r_\chi=2b-2+s,\qquad
           \kappa_\chi=\phi_*\left(K_B+\sum_{a\in\Sigma}a\right)\in E,
\tag{1}
$$
其中 $E$ 的各次数 Picard 分量按群和识别为 $E$。

**手证。** $M_\chi$ 的 Betti 实现只在一次，维数 $r_\chi$。它的卷积行列式 $D(M_\chi)$ 在相对 Chow 中支撑于 $\kappa_\chi$。

## 一　维数与亏秩

$M$ 只留一次。沿 $C\to B$ 推前再取 $\chi$，得一般秩一、在 $\Sigma$ 恰为零的有限单值层。再沿 $\phi$ 推前，其在 $x\in E$ 的亏秩为
$$
       m_{\chi,x}=\sum_{a\in\phi^{-1}(x)}
               \left(e_a(\phi)-1+\mathbf1_\Sigma(a)\right)
\tag{2}
$$
因为在分歧处取惯性不变量，$e_a$ 为局部分歧指数。切去 $1-R_C$ 只去一份平展局部系统，不改变亏秩。将 $m_{\chi,x}$ 求和及按 $x$ 加权求和，按 Hurwitz 公式正给 (1)。欧拉积分给所需一次维数。若 $r_\chi=0$，由 296 直和项的消失 $M_\chi=0$，(1) 给 $\kappa_\chi=0$，结论成立。

此后写 $k=r_\chi>0$。必有 $k\ge2$，因为 $\chi$ 是一维且在全部分歧点的经线上乘积为一，$s$ 不会等于一。以 $U=E-\{\kappa_\chi\}$ 为和底。单槽层移一位后是 293 第二节单槽复形的直和项，故任一秩一扭曲的全局上同调集中于零。由主册 PeriodTest 312，普通对称后的和映射直像在 $U$ 为零。其证明在复系数下逐字适用，反常性检验原本即为复系数，常数尾相消只用 (2)。

## 二　有效分歧非空

这里 $s\ge2$，$k=2b-2+s$。暂时不取 $R_C$，只按每个位置取 $\chi$ 再作普通对称。与 [288](./sum-finite-row.md) 相同，令
$$
                K=\ker(\chi^{\boxtimes k})\rtimes\mathfrak S_k.
$$
商 $C^k/K$ 是 $\operatorname{Sym}^k B$ 上的循环盖，以 $C/\ker\chi$ 的 Kummer 函数作乘积给出。除去标记 $\kappa_\chi$ 的逆像后，对 $\operatorname{Pic}^k B$ 中余下每枚 $L$ 都有
$$
                H^1(B,L)=H^1\left(B,L(-\sum_{a\in\Sigma}a)\right)=0.
$$
前者由次数，后者由唯一例外 $K_B+\sum a$ 已被删掉。因此 Abel 是射影丛，且求值于 $\Sigma$ 的 $s$ 张线性式相互独立。于是 288 第一、二节的局部齐次方程、单坐标乘法群、任意换底 Chow 消失逐字适用。此处相对于 $\operatorname{Pic}^k B$ 开部作局部分片，测试可先沿 $W\to U$ 换底，再在所得 Picard 参数上逐层取 Chow 局部化。特别以 $C^k|_U$ 作 $W$，作用于相对对角，得相对对应在 $U$ 零。再复合 $R_C^{\boxtimes k}$，正是所求结果。

## 三　无有效分歧

此时 $k=2b-2$ 且 $b\ge2$。包括 $\chi=1$。仍取上面的 $K$。令 $J=\operatorname{Pic}^k B$，则有某一有限平展同源的平移 $J'\to J$ 使
$$
               Y'=C^k/K
                   =\operatorname{Sym}^k B\times_J J'.
\tag{3}
$$
确实 $B'=C/\ker\chi\to B$ 是连通平展循环盖，对应一个 $\pi_1(B)$ 的循环商。选定起点，把 $J$ 辨为 Jacobian。由 Abel 一点嵌入在整一次同调给同构，这个循环商来自 $J$ 的一张平展同源，故在 $B'$ 上有到 $J'$ 的相容提升。把 $k$ 枚提升相加给 $C^k\to J'$，换层按各槽在循环群中的像之和作用，置换不动。故给出 (3) 从左到右的有限态射。对 $B$ 上各异 $k$ 点组成的一般除子，两侧按相加后标号恰一一对应。右边是光滑簇，故给同构。

$q:C^k\to Y'$ 有限平坦。所求幂等 $P$ 满足
$$
     P=pPp,\qquad p=q^*q_*/\deg q,\qquad
           \bar P=q_*Pq^*/\deg q,\qquad P=q^*\bar Pq_*/\deg q.
$$
因为 $p$ 是 $K$ 平均。每个式子均在相对环中成立，按 [295](./sum-finite-point.md) 第二节的有限平坦核对即可。$Y'|_U\to U$ 光滑，纤维仍是若干张平移阿贝尔簇上的射影丛，因为 $K_B$ 所在的和已删去。由第一节，$\bar P$ 的一般纤维在 Betti 上零，故和 [293](./sum-finite-primitive.md) 第三节一样，由 Kimura 幂零性、可数域上的泛点及有理等价铺开，$\bar P$ 在某一稠密开部上为零。在剩余有限个参数上，由局部化写成纤维循环推前。每个这样的参数附近 $Y'$ 到底光滑，故在该处支撑的两项相对复合为零。具体如 [294](./sum-finite-vertical.md) 第一、二节，光滑纤维的法线平凡且无例外，故中间拉回对角 $K$ 类全零。不同参数的两项不相交。于是 $\bar P=\bar P^2=0$ 于 $U$，故 $P|_U=0$。

即使以复系数表述，这里需要铺开的只有有限组代数数系数。可以先取有限分圆系数，或把有限个复系数按一组有理基展开，分别铺开。全论证不需要 $C^k$ 的有序和纤维具备有限维动机。
