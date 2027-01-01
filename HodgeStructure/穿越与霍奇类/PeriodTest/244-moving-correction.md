# 244　允许线丛移动后，仍可准确扣去全部原簇常值方向

工作手证。取 $X$ 光滑连通复射影，$\dim X=2p\ge2$，$m=2p-1$。光滑连通射影底 $B$ 上给每个纤维都是有效真除子的族 $Y\subset X\times B$。令 $f:Y\to B,\ g:Y\to X$。现在按 $X$ 在前的约定写
$$
       [Y]=h\boxtimes1+\eta+1\boxtimes l,\quad
       \eta=\sum_i a_i\boxtimes b_i\in H^1(X)\otimes H^1(B),
                  \qquad h\text{ 丰沛}.
$$
不假设除子的线丛固定，不要求一般成员光滑。取有理霍奇类 $\alpha\in H^{2p}(X)$，$Z_\alpha$ 仍是 [243](./243-relative-pairing.md) 的非零检出集。不用 $\alpha$ 已经代数。

令 $H=H^m(X)$，$L_h:H\to H^{m+2}(X)$ 为乘 $h$ 的同构，$q_h(v,w)=\int_Xvwh$。定义
$$
 \begin{aligned}
       v_i&=L_h^{-1}(\alpha a_i),\\
       \kappa_\alpha&=\left(\int_X\alpha^2\right)l+
                    \sum_{i,j} q_h(v_i,v_j)\, b_i b_j .
 \end{aligned}                                                       \tag{1}
$$
所有箭头只用于上同调。和式按有序位置计，已包含两项交错后的系数二。它是 $B$ 上的有理 $(1,1)$ 类。令 $D_i$ 表示很一般纤维的分量解消，置
$$
                 h_0=\sum_i h^{p,p-1}(D_i)-h^{p,p-1}(X).
$$
**支撑结论。**
$$
           \boxed{\qquad \kappa_\alpha^{\,h_0+1}
                      \big|_{B\setminus Z_\alpha}=0.\qquad}            \tag{2}
$$
因此即使线丛变化，也能扣掉一般成员中**全部**来自原簇的奇次常值方向。代价是将原来的 $l$ 换成可在 $X$ 上直接计算的二次式。若 (2) 的幂在射影底上非零，便强迫一个新的非零限制。无需预估单值或搜索已有代数循环。

## 一　混合项的符号

在 $B^\circ=B\setminus Z_\alpha$ 上按 [239](./239-swept-divisor.md) 取 $\theta_\alpha\in H^1(B^\circ,R)$，$R=R^m f_*\mathbb Q$，配对 $Q$ 用纤维带重数积分。采用 Leray 乘法中底项在前的约定。$Q$ 在原簇的常值项恰为 $q_h$，故仍非退化。

$\theta_\alpha$ 与 $\beta\in H^m(X)$ 按这个次序相乘时，底上第二项次数为零，交换号为正。故
$$
 Q(\theta_\alpha,\beta)=(\operatorname{pr}_B)_*
         ((\alpha\beta\boxtimes1)[Y])
    =\sum_i\left(\int_X\alpha\beta a_i\right)b_i
    =-\sum_i q_h(v_i,\beta)b_i .
$$
所以常值部分的投影为 $-\sum_i b_i\otimes v_i$。两份 $\theta_\alpha$ 相乘则第二份的底次数一要越过第一份的纤维奇次 $m$，故
$$
              -Q(\theta_\alpha,\theta_\alpha)
                       =\left(\int_X\alpha^2\right)l .
$$
扣去常值项后的自配对恰为 $-\kappa_\alpha$ 的限制。不能只删除常值项而保留原来的高度。若一开始把底项和纤维项的顺序颠倒，两份一次读数共同换号，最终 (1) 不变。

按 [242](./242-forced-adjacent.md) 将一般纤维解消族铺到适当一般有限换底的稠密开部 $U$ 上。在全部 $L=\bigoplus H^m(D_i)$ 中的常值项仍有同一配对。将其正交补记为 $W$。用 242 第一节的拓扑扩张及每个纤维的零限制，得到 $W(p)$ 上的可容许正规函数，在 $B^\circ$ 的全部边界点局部拓扑分裂。通过 $j^\circ_*W$ 在 $B^\circ$ 上的配对仍是上述 $-\kappa_\alpha$，因常值部分的投影和配对都由稠密开集决定。由 243 式 (2) 与一般有限拉回单射，即证本页 (2)。

若在一次检验中还要求扣掉曲线来源，须当心已删去常值投影后的读数未必与曲线正交。可以只删除那些与 $H$ 正交的实际曲线来项，此时维持 [240](./240-swept-curves.md) 的 $\alpha\perp A^p(X)$ 假设即可。

## 二　一维 Picard 参数上的端点公式

沿一条光滑射影曲线 $C$ 取 $X$ 上一族丰沛线丛 $\mathcal L$，规范化使在某一 $x_*\times C$ 上平凡。令 $E=(\operatorname{pr}_C)_*\mathcal L$ 局部自由且换底给出全部截面，秩 $r\ge1$。取直线射影丛 $B=\mathbb P_C(E)$，每一点给出对应非零截面的零除子。设 $\xi=c_1(\mathcal O_B(1))$，$\pi:B\to C$。规范化后 $l=\xi$，$\eta$ 来自 $X\times C$。写 $\delta=\int_X\alpha^2$，并把 (1) 的第二项记成 $\pi^*\tau_\alpha$。由 $\pi_*(\xi^{r-1})=1,\ \pi_*(\xi^r)=-c_1(E)$，
$$
               \int_B\kappa_\alpha^r
                =\delta^{\,r-1}
                      \big(-\delta\deg E+r\deg\tau_\alpha\big).        \tag{3}
$$
特别在原固定线性系恰好达到 $h_0=r-1$，因维数相等而不能应用 242 时，只要 (3) 非零即强制在这一条扭转曲线内有检出。若所有 $v_i=0$，判定只剩 $\deg E\ne0$ 和自交非零。这里的 $r$ 是束的秩，恰为整个射影丛维数。

例如有满射 $f:X\to C$，$C$ 属 $q>0$。取 $\mathcal L=L\boxtimes\mathcal O$ 乘由 $f$ 与第二槽拉回的 $\mathcal O_{C\times C}(\Delta-c_0\times C-C\times c_0)$，$c_0=f(x_*)$。若所有正次直像为零，Grothendieck–Riemann–Roch 给
$$
                      \deg E=-q\,\chi(F,L|_F)
$$
其中 $F$ 为一般光滑纤维。事实上 $C\times C$ 的混合一次项之平方除二是 $-q$ 倍点类，在 $X$ 上拉回第一槽点类后按纤维积分即得。$F$ 正规丛平凡，故 Todd 类限制正是 $\operatorname{td}(F)$。此计算只给出检验量，不据此断言所有高扭一般纤维的相邻型数都小。

## 三　一份等于实际退化循环的计算

现在取 $X=\mathbf P^1\times C$，$u$ 和 $w$ 分别表示两因子的次数一点类，$\alpha=u-dw$，$d>0$。在 $C\times B$ 上取线丛 $\mathcal M$，沿 $C$ 次数 $d$。写
$$
            c_1\mathcal M=dw+\sum a_i\boxtimes b_i+l .
$$
取两份截面 $s_0,s_1$，没有一根 $C$ 纤维上两份同时恒零，一般纤维上没有公共零点，并且共同零方案 $R\subset C\times B$ 为空或余维二。令 $Y$ 的方程为
$$
                         x_0s_0+x_1s_1=0 .
$$
则 $h=u+dw$，$\delta=-2d$，$H=H^1(C)$，$q_h$ 为通常的曲线交型，且 $v_i=a_i$。一般成员为一张图，同构于 $C$，故 $h_0=0$。这次 (1) 可在实际几何上完全核算，
$$
          \boxed{\quad -\kappa_\alpha=(\operatorname{pr}_B)_*[R].\quad}  \tag{4}
$$
因为 $[R]=c_1(\mathcal M)^2$，其中混合项平方沿 $C$ 推出时为 $-\sum(\int_Ca_i a_j)b_i b_j$，负号来自一次因子交换。

实际上检出集恰是 $R$ 向 $B$ 的投影。无公共零点的成员是一张次数 $d$ 的图，限制次数为零。有公共零点即含一条 $\mathbf P^1$ 纤维，限制次数一。投影有限，因为每根曲线上至少有一份截面非零，故 (4) 用的就是全部带重数的检出分量。取 $B=C$、上节的规范化对角扭转、两槽次数分别为 $d,s$，则 $\deg R=2ds-2q$。$d,s$ 充分大时可取一般截面使所有条件成立。这也校准了 (1) 中必须保留的混合项与符号。
