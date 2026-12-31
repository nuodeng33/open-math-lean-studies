# 从一阶邻域的小余维参数族直接读出原簇有理代数循环

**工作手证。** 取 W1259 的 $X,L,n=2p\ge4$ 与 $0<\epsilon<1$。$d$ 充分大。设 $T$ 光滑不可约，$\phi:T\to |L^d|$ 取值于光滑截面开部，像闭包 $P$ 满足
$$
 c_0=\operatorname{codim}P\le(1-\epsilon)\frac{d^p}{p!}.
$$
令 $Y_T\subset X\times T$ 为关联，在 $2Y_T$ 上给一份有理向量丛差 $E$。则
$$
 \boxed{\quad j_{B_t}(E_t)\in A^p(X)
             =\operatorname{cl}(CH^p(X)_\mathbb Q)
 \quad\text{对每个 }t\in T.\quad} \tag{1}
$$
这些值相同。无需先假定读数为有理霍奇类或其本原投影代数。

## 1　多截面与迹

W1259 给出同一个读数 $\alpha$，并在缩小后给出
$$
 \gamma_T\in \operatorname{Hdg}^p(X\times T),\qquad
 \gamma_T|_{Y_T}=\operatorname{cl}(z_T),\qquad
 \gamma_T|_{X\times\{t\}}=\alpha ,
 \quad z_T=\operatorname{ch}_p(E|_{Y_T})\in CH^p(Y_T)_\mathbb Q.
$$
在 $T$ 到 $P$ 的泛纤维取一个闭点，取闭包和正规化，并进一步缩小 $P$ 的稠密光滑开部 $U$，得到光滑多截面 $C\to T$，复合 $g:C\to U$ 有限 étale，次数记为 $r$。这里只需有限可分扩域，不需要原来的 $T\to P$ 泛有限。

将循环和霍奇类拉回为 $z_C,\gamma_C$。可直接拉回丛与陈特征。令
$$
 z_U=\frac1r (g_Y)_*z_C,\qquad
 \gamma_U=\frac1r (1_X\times g)_*\gamma_C .
$$
第一个箭头为关联的有限 étale 映射。对应方块笛卡儿，有限 étale 迹和限制交换，故 $\gamma_U|_{Y_U}=\operatorname{cl}(z_U)$。迹保持有理霍奇类。每张局部分支给同一个原簇读数，故 $\gamma_U$ 在纤维上仍给 $\alpha$。

## 2　实际循环

令 $M=\dim P$，$h$ 为参数超平面类，$l=d\,c_1(L)$。取 $z_U$ 在 $Y_P$ 内的任意循环闭包 $\bar z$。由[第 17 份](./17-compact-test.zh.md)即有
$$
 \boxed{\quad
 \alpha=\operatorname{cl}
 \left[
 \frac1{\deg P}\,
    (\pi_X)_*\left(
        \sum_{j=0}^{M-1}(-l)^j h^{M-1-j}\cap \bar z
    \right)
 \right].\quad}
 \tag{2}
$$
只在上同调层次断言不同多截面和闭包选择给相同读数。W1259 已将开部所得常值延到所有标记点。故 (1) 成立。

## 3　回到任意指定光滑成员

给 $B\in|L^d|$ 任意光滑成员和 $2B$ 上有限多个非零向量丛 $E_i$，取 $a_i\in\mathbb Q$，令
$$
 H=\sum_i h^2(2B,\mathcal E nd_0 E_i),\qquad
 \alpha=\sum_i a_i j_B(E_i).
$$
由 W1261 前两节的相对 Quot 与迹零障碍计算，过原点确有参数像余维至多 $H$ 的不可约分量，并携带全部标记丛。取该分量的约化及稠密光滑开部。若 $H\le(1-\epsilon)d^p/p!$，则 (1) 给出有理代数常读数。读数的正则性把这个常数延到原标记点，即使原点在分量的奇异部分也适用。因此
$$
 \boxed{\quad H\le(1-\epsilon)\frac{d^p}{p!}
       \quad\Longrightarrow\quad \alpha\in A^p(X).\quad} \tag{3}
$$
$d$ 下界只依赖 $X,L,\epsilon$，未限制各丛的秩、Hilbert 多项式或所取成员的一般性。

## 4　固定原簇、固定方向的完整二分

采用 W1262 的 $b_d(\alpha)$，$\alpha$ 任取于 $H^p(X,\Omega_X^p)$。空集代价为无穷。现在对固定 $X,L$ 有
$$
 \begin{aligned}
 \alpha\in A^p(X)&\ \Longrightarrow\ b_d(\alpha)=O(1),\\
 \alpha\notin A^p(X)&\ \Longrightarrow\
      \liminf_{d\to\infty}\frac{p!\,b_d(\alpha)}{d^p}\ge1 .
 \end{aligned}
$$
上界由 W1262 第一节把环境循环消解为固定有限份向量丛，负扭转消失使其二次障碍最终不随 $d$ 改变。下界对每个固定 $\epsilon$ 使用 (3) 的逆否命题，然后让 $\epsilon$ 趋零。特别地
$$
 \boxed{\alpha\in A^p(X)
   \iff b_d(\alpha)=O(1)
   \iff \liminf_{d\to\infty}\frac{p!\,b_d(\alpha)}{d^p}<1.}
$$
即使类已有余维一支撑，这次也落入同一二分。证明不依赖更低余维的霍奇猜想。尚未证明对所有有理霍奇类都能构造低于门槛的表示，也未证明门槛常数在所有原簇上一致最佳。
