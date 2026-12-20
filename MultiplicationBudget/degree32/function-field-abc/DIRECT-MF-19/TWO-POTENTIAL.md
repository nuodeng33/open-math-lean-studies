# A 图的二维驻点势障碍

固定 [J14 §2](../J14/README.md) 的首一中心化目标，最后模
\(E=\langle1,X,X^2,X^4\rangle\)。把四项
\(y=(Y_8,Y_6,Y_5,Y_3)\) 留空，其余 23 项称为高部。
[J44N §5](../J44N/README.md) 的自然修正一形式一般没有积分因子。
[J44Y](../J44Y/README.md) 排除了在整个形状空间上的一类仿射势。
以下允许先在三维形状空间上选二维曲面，再在曲面上寻找驻点。

**结论。** 在一般高部的任一普通三维形状开支上，任选非零常系数线性泛函
\(\ell\in(\mathbb R^4)^*\)，可以依赖高部。用 \(\ell\) 消去末读出，
得下面的三分量一形式 \(\alpha_y\)。不存在覆盖开支中某个非空开集的
二维光滑局部叶族，使每张叶上 \(\alpha_y\) 对同一开集内的全部 y
都能乘以非零积分因子而成为梯度。
这里同一叶须保持不动，积分因子允许随叶上位置和标量 \(\ell y\) 变化，
也允许依赖高部及叶本身。就算只求局部闭一形式，结论也成立。

这排除了将三行中的两行用上述办法一并改为驻点式，再用剩下一行定高度。
它不排除按具体低靶重选叶、因子任意依赖全部低靶、在例外集上单独取一张曲面，
或使用其它方程。未判定实覆盖或 \(d(6)\)。

## 1. 三个角度与实际读出

原末式为 \(M^2-N^2+rT+sD\)，其中 \(N=qT+jD+n_4X^4+n_2X^2+n_1X\)，
\(D=X^8+A X^6+B X^5+\chi X^3\)。设 \(q\ne0\)，改取
\[
 Z=N-r/(2q),\qquad \rho=s-rj/q,\qquad
 Y^0=M^2-Z^2,\qquad Y=Y^0+\rho D\bmod E .
\]
同样用 D 表示列 \((1,A,B,\chi)\)，f 为 \(Y^0\) 的四低项。
沿 s 的平移只改 \(\rho\)。在原图微分可逆处固定高部、再固定第八项，
用第六、五、三项作形状的局部坐标。因 \(D_8=1\)，这给出的确是
读出直线的一个横截面。记 \(a,b\) 为第五门四次因子的二、一次项。

取 \(\lambda=\frac12\log((M+Z)/(M-Z))\)，res 取无穷远 Laurent 展开的
负一次项。由 \(Y^0\,d\lambda=M\,dZ-Z\,dM\) 及原门的前缀系数，有
\[
 n=(\operatorname{res}X^i\lambda)_{i=8,6,5,3}
   =q(2ab,-b,-a,1),\qquad
 \operatorname{res}(E\lambda)=0,\qquad
 d\operatorname{res}(Y^0\lambda)=n\cdot df .
\]
确实 \(\lambda=Z/M+O(X^{-12})\)，
\(M-(X^4+aX^2+bX+\sigma)Z/q\) 对适当常数 \(\sigma\) 至多十次，
所以到负九次只需展开该四次式的倒数。因而
\[
 d\psi_y=(y-f)\cdot dn,\qquad
 \psi_y=(y-f)\cdot n+\operatorname{res}(Y^0\lambda).
\]
若以未改动的势取驻点，\(dn\) 的零化方向是
\(e_*=(1,2a,2b,2ab)\)，即 \((X^4+aX^2+bX)^2\bmod E\)。
这条方向使第四次因子的守卫 \(\chi-Ab-Ba+2ab\) 消失。
因此须保留读出修正。写
\[
 \omega=D\cdot dn,\qquad u=\ell D,\quad v=\ell f,\quad W=\omega/u,
 \qquad \alpha_y=d\psi_y-(\ell y-v)W .                              \tag{1}
\]
在 \(u\ne0,\ \ell e_*\ne0\) 及 \((a,b,q)\) 为局部坐标处，
\(\alpha_y=0\) 正好是 \(y=f+\rho D\)。因为向量
\(y-f-(\ell y-v)D/u\) 已在 \(\ker\ell\) 内，且
\(z\mapsto z\cdot dn\) 在该三维空间上是同构。
任何固定非零 \(\ell\) 的 \(\ell e_*\) 都不在角度开集上恒零。
以下只在能以 \(\ell\) 消元的开部讨论。

## 2. 同时对四低项成立的必要三次式

固定一张叶，设 \(g\alpha_y\) 的拉回闭，g 处处不为零，沿叶至少 \(C^1\)。
先固定 \(\ell y\)，对同一标量下的两组 y 相减。由上面的同构，
\(z\cdot dn,\ z\in\ker\ell\) 在每一点限制到叶上仍张满余切空间。
于是 \(dg\wedge(z\cdot dn)=0\) 迫使 g 沿叶局部常值。
再变化 \(\ell y\)，由 (1) 得到两条在叶上的必要条件
\[
                         dW=0,\qquad dv\wedge W=0.                    \tag{2}
\]

在 \(\omega\wedge d\omega\ne0\) 处令 R 是 W 的 Reeb 向量场，即
\(W(R)=1,\ i_R dW=0\)。用上述三个形状坐标，把一形式写成列向量。
置 \(c=\operatorname{curl}\omega\)，则
\[
 c=\sum_i \nabla D_i\times\nabla n_i,\qquad
 R=\frac{u c-\nabla u\times\omega}{\omega\cdot c}.
\]
因此 R 对 \(\ell\) 线性。由 (2) 第一式，叶的切平面含 R。
第二式再给出 \(\eta=dv-R(v)W\) 沿叶为零。
在 \(\eta\ne0\) 处切平面只能是 \(\ker\eta\)，故
\(\eta\wedge d\eta=0\)。代入 \(dW(R,\cdot)=0\) 可得
\[
                        dv\wedge d(R(v))\wedge\omega=0.              \tag{3}
\]
具体地，\(\eta\wedge dW=0\) 因 \(\eta(R)=0\)，余下即 (3) 乘 \(-1/u\)。
在 \(\eta=0\) 处 \(dv\) 与 \(\omega\) 已成比例，(3) 仍成立。
故若这些曲面覆盖一个开集，则同一 \(\ell\) 的 (3) 在其上恒成立。
这个三形式的系数是 \(\ell\) 四个分量的齐次三次式。

## 3. 在同一高部排除全部 \(\ell\)

用 [two_potential.py](two_potential.py) 在原图的有理点
\(x_i=(i^2+2i-3)/37,\ 1\le i\le27\) 计算。脚本只用 Python 标准库，
运行 `python -IB two_potential.py`，保留断言。

先以整数节点 0 至 8 对每个源变量作精确插值，得 27 阶导数矩阵。
原图总次数至多六，插值阶足够。两次约化均可逆。
把 \(Y_8\) 及全部高部固定，只给 \(Y_6,Y_5,Y_3\) 加三个形式变量。
逐阶用同一逆矩阵求原图局部逆至五阶，复合回原图核对全部系数。
另核 \(\sum df_i\wedge dn_i=0\) 至四阶。
式 (3) 最多用二阶导，故可准确取得至三阶的全部系数。
将 \(\ell\) 的 20 个三次单项式作列，以三个形式变量至 k 阶的单项式作行。

| 素数 | \(\det \partial(a,b,q)/\partial(Y_6,Y_5,Y_3)\) | \(\omega\cdot c\) | \(k=0,1,2,3\) 的秩 |
|---|---:|---:|---|
| 1009 | 564 | 62 | 1, 4, 10, 20 |
| 65521 | 20849 | 32162 | 1, 4, 10, 20 |

一次满秩约化已足以证明特征零下相应有理函数非零。
所有计算随原源有理变化，故在一个稠密代数开集内，若 (3) 在点的邻域内
对某个固定 \(\ell\) 恒零，则 \(\ell\) 的全部三次单项式为零，矛盾。
这里对同一高部只动三个形状坐标，故也排除了按高部选择 \(\ell\)。

最后，原 27 维源中这些有理函数的例外集至多 26 维。
投到 23 个高部变量后，对一般高部其纤维至多三维。
在原图正则处，形状开集配读出小区间是四维的，因而总能选到上述好点。
若要改变固定的第八槽，只须沿读出线另取横截面，f、D、n 均不变。
式 (3) 是内在三形式，恒零性也不依赖截面。故一个普通形状开支不能
避开满秩检验。全篇为经典推导及有限域计算，未作 Lean 形式化。

## 4. 附记：在同一八次式上比较三个图

为看清 (1) 的修正，另给一组共用坐标。
下文的 C 是 B、C 图的实际八次因子。在 A 图中 C 由十二次半差求出，
通常不同于本页第一节的八次读出 D。这一点区别于
[J44F](../J44F/README.md) 的共同规范旗。

记 \(x,y_*,z\) 为 \(\sqrt Y\) 的 14、13、11 次系数。取
\(K=q^2>0\)，以及无七次项的首一八次 C，满足
\[
 C_6=A_0,\quad C_5=B_0,\qquad
 C_3=\tfrac52 A_0 B_0-y_*A_0-xB_0+2z/3 .
\]
连同 C 的四个 E 槽共七个实参数。用无穷远首一展开，记
\[
 H=C^{3/2},\quad T_*=\sqrt{Y/C^3+K},\quad
 [T_*]_+=e+\sigma,\quad e=X^4+aX^2+bX .
\]
方括号取全部非负次。展开即得
\(a=x-3A_0/2,\ b=y_*-3B_0/2,\ \operatorname{res}T_*=0\)，
其中末式等价于上面的 \(C_3\) 条件。

**A 的真实低式。** 置
\[
 M=[HT_*]_+,\quad W_-=HT_*-M,\quad
 P=[H-T_*W_-/K]_+,\quad G=M-(e+\sigma)P,\quad
 V=Y-M^2+KP^2 .
\]
这给出全部 A 逆的候选。反向由第一节取 \(P=Z/q,\ C=[P^{2/3}]_+\)，
则 \(P-H\) 至多三次，且 \(P_{10}=3A_0/2,\ P_9=3B_0/2\)。
第五门给 \(\operatorname{res}(\sqrt Y/P)=0\)，换分母为 H 不改留数。
\(Y+KH^2-M^2\) 至多十五次，故 M 的恢复式成立。
又有
\[
 V=2H\{T_*W_-+K(P-H)\}-W_-^2+K(P-H)^2 .
\]
最后两项至多六次。依次消去 15 到 12 次，恰给上面的 P。
故 \(V_{11,10,9,7}=0\) 等价于
\(\operatorname{res}(E(Y/H-T_*M))=0\)，因为 H 缺 11 次。

写 \(c=x-2a,\ d=y_*-2b,\ g=G_{10},\ j'=G_9,\ w=G_7-cj'-dg\)。
在 \(gj'w\ne0\) 上还须取
\[
 \delta=2gj'/w,\qquad A=c+g/\delta,\quad B=d+j'/\delta,\quad
 \chi=P_7-A P_9-B P_{10}+2AB,\qquad
             (V_6,V_5,V_3)=V_8(A,B,\chi).                            \tag{4}
\]
确实令 \(T=P-P_8D-\operatorname{proj}_E P\)，
\(D=X^8+A X^6+B X^5+\chi X^3\)。第五门要求
\[
 M-(T+(P_8+\delta)D)e-(\sigma-\delta)T
   \in\langle1,X,\ldots,X^6,X^8\rangle .
\]
比较 10、9、7 次正好是
\(g=\delta(A-c),\ j'=\delta(B-d),\ G_7=A j'+B g\)，解得 (4)。
最后取 \(N=q(P-P_0)\)，\(r=-2KP_0,\ s=V_8-2KP_8P_0\)。
另验 [J14](../J14/README.md) 两个门主元不为零即可直接回读。
所以 (4) 不能用 \((2a,2b,2ab)\) 替换。

**B、C 的对应。** 用 [J44AF §1](../J44AF/README.md) 及
[J44AH §1](../J44AH/README.md) 的高式，这里的 \(C T_*\) 正好是两页的形式根。
两图均须 \(\operatorname{res}(CT_*)=\operatorname{res}(eCT_*)=0\)。
另取一个实数 m，写
\[
 M_0=[CT_*]_+,\qquad M_1=M_0+m,\quad
 N_1=qC+\{m e-(CT_*)_{-2}X^2-(CT_*)_{-3}X\}/q .
\]
则 B、C 余下的真实条件依次是
\[
 \begin{aligned}
 Y-C(M_1^2-N_1^2)&\in E+\langle C,CN_1\rangle+(M_1+N_1)E,\\
 Y-C(M_1^2-N_1^2)&\in E+CE+\langle C^2,M_1\rangle .
 \end{aligned}
\]
第一行的 \(CN_1\) 系数用半差常数的平移实现，第二行直接用原读出。
与 A 比较有
\[
 [\sqrt C\,M_1]_+-M\in E,\quad
 (M_0\bmod C)_{6,5,3}
  =(g,j',(T_*)_{-5}+A_0j'+B_0g).
\]
第一式因 \(CT_*-M_0\) 从负二次或更低起，第二式用
\(g=(T_*)_{-2},\ j'=(T_*)_{-3}\)。
上述是同一组候选参数上的等式，不能推断满足 A 的参数也满足 B 或 C。
