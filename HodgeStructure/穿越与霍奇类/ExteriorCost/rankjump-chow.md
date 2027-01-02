# 线性射影丛只跳一阶时，任意退化底上的整数 Chow 群完全分裂

对复射影概形 $U$，给两份向量丛间的箭头
$$
               \varphi:E\longrightarrow F,\qquad
               \operatorname{rk}E=b+r,\quad \operatorname{rk}F=b
$$
其中 $r,b\ge1$。假定每个点的秩至少 $b-1$。以 $C$ 记最大子式同时消去的概形，允许非约化、非纯维、过量维数。令
$$
        T=\{(x,[w])\in\mathbf P_U(E):\varphi_x(w)=0\},\qquad
        \pi:T\to U,\qquad H=c_1(\mathcal O(1)).
$$
取直线约定。$T_C$ 是 $C$ 上秩 $r+1$ 丛的射影丛，记投影 $\tau$，闭包含 $j:T_C\to T$。

**手证。** 有整系数分解
$$
   \operatorname{CH}_k(T)\ \simeq\
       \bigoplus_{i=0}^{r-1}\operatorname{CH}_{k-i}(U)
                       \oplus\operatorname{CH}_{k-r}(C).
\tag{1}
$$
末项的正向箭头恰为 $J=j_*\tau^*$。所有操作可在多乘任意复射影概形后同作。与 [平行 KS 第 491、492 页](../K3Network/491-contact-zero.md) 类似，先在退化底上估算一项余量；本次是线性方程，故连末行也能整消去。

## 一　一次吹起

记 $p:\widetilde U=\operatorname{Bl}_C U\to U$，$i:D=p^{-1}C\hookrightarrow\widetilde U$，$p_0:D\to C$。$D$ 为有效 Cartier 除子。置
$$
    Q=\operatorname{coker}(\varphi|_C),\qquad
    F'=\ker(p^*F\to i_*p_0^*Q).
$$
$Q$ 是线丛，$F'$ 是秩 $b$ 丛，$p^*E\to F'$ 满射。确实逐点取 $b-1$ 阶可逆块后，$\varphi$ 化成单位块与一行 $g_0,\ldots,g_r$，该行的理想恰为 $C$ 理想。吹起上这些函数共同生成 $\mathcal O(-D)$，所以 $F'$ 就是保留单位块并将最后一行的靶换成 $\mathcal O(-D)$。包含于 $C$ 的整分量即使不在吹起中出现，以上表述也成立。

写 $K'=\ker(p^*E\to F')$。限制到 $D$，有正合列
$$
          0\to K'|_D\to p_0^*\ker(\varphi|_C)
                 \longrightarrow p_0^*Q\otimes\mathcal O_D(-D)\to0 .
$$
末项是 $F'|_D\to p^*F|_D$ 的核，按上式及 Cartier 自交直接得到。因此 $T'=\mathbf P(K')$ 适当映到 $T$，在 $C$ 外同构，在 $D$ 上的逆像 $T'_D$ 是 $D\times_C T_C$ 中的一张相对超平面，类为
$$
                   H+\ell,\qquad \ell=p_0^*c_1(Q)-c_1(\mathcal O_D(D)).
$$

## 二　从第一行消到最末一行

有右正合列
$$
       \operatorname{CH}_k(T'_D)\to
      \operatorname{CH}_k(T')\oplus\operatorname{CH}_k(T_C)
        \to \operatorname{CH}_k(T)\to0 .
$$
第一箭头取两推前，第二支带负号；第二箭头取和。证明如 KS 491 第一节：子簇与有理函数都在 $T_C$ 内原样提升或由补开上的同构取闭包，故可先调到循环层面推前为零，这时恰由 $T'_D$ 给关系。同样有 $D,\widetilde U,C,U$ 的一行。

用射影丛基，在 $T'_D$ 和 $T'$ 上以 $H^{r-1-a}$ 放入底的 $\operatorname{CH}_{k-a}$ 项，$0\le a<r$；在 $T_C$ 上以 $H^{r-a}$ 放入，$0\le a\le r$。记三处的坐标依次为 $w_a,y_a,z_a$。沿用区间外补零。则第一箭头就是
$$
 y_a=i_*w_a,\qquad
 z_a=-p_{0*}w_a-p_{0*}(\ell\, w_{a-1}).
$$
确实后式在 $D\times_C T_C$ 推超面类再按底推前即可。记 $\delta=c_1(Q)$，有
$$
       p_{0*}(\ell\, w_{a-1})=
         \delta\,p_{0*}w_{a-1}-p_{0*}i^!i_*w_{a-1}.
$$
对中间群取可逆的整三角变换，保持 $y_a$，依次置
$$
           z'_a=z_a-\delta\,z'_{a-1}-p_{0*}i^! y_{a-1}.
$$
在关系上恰得到 $z'_a=-p_{0*}w_a$，连 $z'_r=0$ 也成立。故余核为 $r$ 张底的右正合列余核，加最后一份 $\operatorname{CH}_{k-r}(C)$。这就是 (1)。最后单独一项的逆坐标没有改动，故放进去的箭头确为 $J$。

## 三　同一组正向运算

为与同调严格对齐，另给一份正向基。用 $G$ 表 $\mathbf P(E)$ 上 $\mathcal O(1)\otimes F$ 的局部化顶陈类运算，截面由 $\varphi$ 给出。记 $p_E:\mathbf P(E)\to U$，取
$$
       B_a(u)=H^{r-1-a}\cap G(p_E^*u),\qquad
       A_a(t)=\pi_*(H^a\cap t),\qquad 0\le a<r.
$$
则 (1) 的正向也可取 $\sum B_a+J$。

确实 $A_aJ=0$，$A_a B_i$ 在 $a<i$ 时为零、在 $a=i$ 时恒等，将 $G$ 推到环境用通常顶陈类及射影丛公式即可。配合 $J$ 的单射性得到单射。补开上是通常射影丛基，故按局部化只需在 $T_C$ 上验证满性。在 $C$ 上先取真秩 $b-1$ 像丛给出的正则零集，再用余丛得
$$
 B_a(k_*z)=j_*\big(H^{r-1-a}(H+\delta)\cap\tau^*z\big)
                  \quad(k:C\hookrightarrow U).
$$
这与 $J$ 合在一起正是可逆三角基。这里用 [Fulton, Intersection Theory，第 6、14 章](https://doi.org/10.1007/978-1-4612-1700-8) 的局部化顶陈类及余交公式，闭包含 $k$ 不要求正则。
