# 双三次三维簇 I　由两份一百八十九条线的轨道反向构造边界

**工作手证，须独立审读。** 以下给出具体的、可以逐项验证的循环及其有理 Abel–Jacobi 关系。总线数是 [Batyrev–van Straten 命题 7.4.2](https://arxiv.org/pdf/alg-geom/9307010#page=33) 的已知结果。这里另外计算环境 Chow 类、两族同调零循环的唯一关系及逐项独立性。一般 Calabi–Yau 三维簇上完整 Abel–Jacobi 像有理无限维已有 [Voisin 2000 定理 4](https://webusers.imj-prg.fr/~claire.voisin/Articlesweb/griffithsgroup.pdf#page=3) 等背景。以下只讨论指定的有限批线及其修正，未把 $377$ 当作整份像的秩。尚未核定文献优先权，亦未作 Lean 核验。

记 $X=\mathbb P^2_x\times\mathbb P^2_y$，两份超平面类为 $h,k$。取很一般的光滑 $Y=V(F)$，$F$ 双次数 $(3,3)$，包含记作 $i$。$A$ 是 $Y$ 中的直线 $\{x\}\times\ell_y$ 的集合，$B$ 为另一方向。置
$$
     P=h^2-hk+k^2,\qquad
     D_L=\begin{cases}3[L]-i^*h^2&L\in A,\\
                       3[L]-i^*k^2&L\in B .
             \end{cases}
$$
这里使用 Chow 类，若按实际循环取代表，$i^*h^2$ 可取同一条线所在的整张三次纤维。每个 $D_L$ 因此也是该线两倍减去剩余圆锥曲线。$P$ 为 $X$ 的非零本原类，$P^2=3$，$H^3(X)=0$。每个 $D_L$ 在 $Y$ 上同调为零。事实上 $H^2(Y)$ 由 $h,k$ 张成，分别对两者配对即可。

**工作结论。** $|A|=|B|=189$。在有理 Abel–Jacobi 商
$$
                  H^3(Y,\mathbb C)/(F^2H^3(Y)+H^3(Y,\mathbb Q(2)))
$$
中，$378$ 枚 $D_L$ 的像有秩 $377$。唯一的有理关系由
$$
         \sum_{L\in A}D_L=\sum_{L\in B}D_L=-27\,i^*P
 \tag{1}
$$
的前一等号给出，两份和相同但非零。式 (1) 的两条等号事实上都在 Chow 群中成立。在两族所有直线的 $376$ 维同调零线性组合空间上，Abel–Jacobi 映射因此单射。后一个空间没有加入任何环境修正。

## 一　在 Chow 群中取迹

在 $T=\mathbb P^2_x\times(\mathbb P_y^2)^\vee$ 上记对偶超平面类为 $u$，定义秩二子丛 $U$ 为所参数化直线的向量空间。故 $c_1(U^\vee)=u,c_2(U^\vee)=u^2$。截面 $F$ 限制到对应直线，给
$$
                    E=\mathcal O_x(3)\otimes\operatorname{Sym}^3 U^\vee
$$
的一枚截面。每点可任意指定值，故一般截面横截。若 $U^\vee$ 的根为 $v,w$，对称立方的根为 $3v,2v+w,v+2w,3w$。其第一、二陈类是 $6u,21u^2$。扭转后
$$
 \begin{aligned}
 c_1(E)&=12h+6u,\\
 c_2(E)&=54h^2+54hu+21u^2,\\
 c_3(E)&=162h^2u+126hu^2,\qquad c_4(E)=189h^2u^2 .
 \end{aligned}
$$
末项给 $189$ 条线，另一方向相同。

在 $X\times(\mathbb P^2_y)^\vee$ 中取 $y\in\ell$ 的关联簇 $C$，类为 $k+u$。沿 $C$ 有满射 $E\to\mathcal O(3,3)$，核为秩三丛 $K$。在 $C_Y=C\times_XY$ 上，$F$ 给 $K$ 截面，其零点是所有 $A$ 方向的线及各自唯一的标记。从 $T$ 上的横截零点拉回即知该零点簇是一份光滑曲线的无交并，余维三。因此在 $Y$ 上
$$
                  \sum_{L\in A}[L]
                     =[u^2](k+u)c_3(K).
$$
计算在 $Y\times(\mathbb P^2_y)^\vee$ 中完成，式中 $h,k$ 右端取在 $Y$ 上的限制。因 $c_3(K)$ 为 $c_3(E)-3(h+k)c_2(E)+9(h+k)^2 c_1(E)-27(h+k)^3$，其中 $u$ 的系数为 $54(h^2-hk+k^2)$，$u^2$ 系数为 $63(h-k)$。故
$$
          \sum_{L\in A}[L]=i^*(54 h^2+9hk-9k^2).
$$
乘三再减 $189i^*h^2$ 即得 (1)。交换两份投影同理。

## 二　共同的和不能消失

$P$ 本原是因为 $(h+k)P=h^3+k^3=0$。$i^*P$ 同调为零，它的有理 Abel–Jacobi 值等于 W1167 的普通相对扩张 $\partial_\varnothing(P,0)$，差一个整体符号。具体地，把实际 $P$ 与 $Y$ 正常相交，得到相对开提升。故 $\partial_\varnothing(P,0)=-\partial_C(0,i^*P)$，这里 $C$ 为切片支撑。后一项来自 $H^3(Y\setminus C)$ 的经典带支撑扩张，因 $H^3(X)=0$ 没有环境商修正。可参看 [Kerr–Pearlstein 关于 Abel–Jacobi 扩张的综述](https://www.math.wustl.edu/~matkerr/NF1.pdf)。若它为零，$P$ 在 $H^4(X,Y)$ 上就有有理霍奇提升，这与 W1167 的空边界单射矛盾。

本例符合 W1162 的假设，$\mathcal O(3,3)$ 是很丰沛极化的三次幂且 $K_X(3,3)=\mathcal O_X$。因此两份和都给出了真正的非零本原读数。II 和 III 再说明同一轨道内没有其它关系，两轨道之间也只发生 (1) 的一次抵消。
