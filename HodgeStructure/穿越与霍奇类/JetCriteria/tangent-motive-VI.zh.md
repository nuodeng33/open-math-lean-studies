# 二次切面整分拆六　正则秩差一时的保留中位

沿[第一份](./tangent-motive-I.zh.md)的 $X,L,V,Q,\Delta,D$。保留光滑连通射影 $X$、$\Delta-Z$ 光滑、$q(v)$ 不恒零，现改成

* 零概形 $Z=Z(v)$ 光滑非空，余维 $2r+1$；
* $N_{Z/X}\to L|_Z\otimes V$ 的像在每一点给一份非退化超面。

第二个条件在此余维等价于 $D$ 在 $Z\times Q_y$ 上光滑。确实 $v=0$ 时在 $y$ 方向的微分全为零，底上微分为 $B(dv,y)$。若正交线包含于 $Q_y$，即给奇点，否则处处非零。

该正交线给出 $Z\to\mathbf P(V)-Q$ 的态射；因目标仿射，$Z$ 的每个连通分量射为一点。故逐分量有固定非退化超面 $W\subset V$，且 $N_{Z/X}=L|_Z\otimes W$。下文逐分量采用这个记号，额外的任意光滑射影试验簇用 $Y$ 表。

**结论。** 有整动机同构
$$
  h(D)\simeq\bigoplus_{i=0}^{2r-1}h(X)(i)\ \oplus\ P_\Delta^+(r),
$$
其中
$$
 h(\operatorname{Bl}_Z\Delta)\simeq P_\Delta^+
      \ \oplus\!\!\!\bigoplus_{\substack{1\le j\le2r-1\\ j\ne r}}\!\!\!h(Z)(j).
$$
在最后的拆分中保留了中间一档；不先除以二。$r=1$ 时最后的直和为空。

## 一　吹起的几何

仍记 $\widetilde X,\widetilde D,\widetilde\Delta$ 为第一份所述沿 $Z,\ Z\times Q_y,\ Z$ 的吹起。将拉回 $v$ 除以一次例外方程，得到处处非零的截面。新判别式及新关联分别为 $\widetilde\Delta,\widetilde D$。三份例外为
$$
             Z\times\mathbf P(W),\qquad
 Z\times M_W,\qquad Z\times Q_W,
$$
其中 $Q_W=Q_v\cap\mathbf P(W)$ 光滑奇维，$M_W=M|_{\mathbf P(W)}$。这些说法在非线性截面情形也成立。在局部吹起图把 $v$ 除一次例外后，其在例外上按方向给出 $W\hookrightarrow V$ 的线性包含。$q$ 在该方向上的零为上述光滑真二次面；$B(-,y)$ 在 $W$ 上对每个 $y\in Q_y$ 为非零线性式。因此除以相应次的例外方程后二者在例外上皆光滑且横截例外，无额外分量。按严格变换的闭包定义即为所述吹起，三张新簇亦光滑。例外法线仍有第一陈类 $\ell-H$，记号同第一份。

## 二　只删去成对的层

给 $Q_W$ 取整基 $c_i=a_i|_{Q_W}$，$0\le i\le2r-1$，$a_i$ 如第一份。它们是整基，因为奇二次面在各档自由秩一，互补两项的交数都是一。仍用 $h$ 为超面，$o=c_{2r-1}$ 为点类。令
$$
                    B_0=\{0,\ldots,2r-2\}-\{r-1\}.
$$
在 $F=Z\times Q_W$ 的 $j,p$ 如第五份，取
$$
        U_i(z)=j_*(c_i p^*z),\qquad
        R_i(x)=-p_*(c_{2r-2-i}j^*x),\qquad i\in B_0.
$$
$\int_{Q_W} h c_i c_{2r-2-i}=1$ 在这些档全部成立，删去的 $i=r-1$ 处该数是二。因而 $RU$ 仍为单位上三角阵，消掉 $U$ 的自伴整投影给出
$$
                   P_\Delta^+=\operatorname{im}(1-U(RU)^{-1}R).
$$
注意 $U_i$ 移同调维数 $2r-1-i$，正是结论中删掉的各个 $j$。对 $j_*$ 的输入 $c_{r-1}$ 及 $o$，每项 $R_i j_*$ 仍只给 $\ell$ 的倍数，因为所有未乘 $\ell$ 的配对在 $i\in B_0$ 上为零。

## 三　方向关联上的两个补项

$M_W\to Q_y$ 为秩 $2r$ 向量丛的射影化，该丛是 $W\otimes\mathcal O\to\mathcal O(1)$ 的核。保持第二份的旗标选择，方向上的无零点分拆给出
$$
 \{H^a a_i(y):0\le a\le2r,\ 0\le i<2r\}
                     \quad\sqcup\quad
                \{T_W(c_i):0\le i<2r\}.
$$
其中以下项经 $\pi_{y*}$ 给 $\operatorname{CH}(Q_y)$ 的整基：
$$
      H^{2r} a_i(y)\mapsto h a_i(y),\qquad
           T_W(c_{r-1})\mapsto 1,\qquad T_W(o)\mapsto\lambda .
$$
第一份由射影丛公式。后两份也可直接由第二份的对称旗标 $\mathcal C$ 得到。在 $Q_W$ 上计算 $T_W$ 后再向整个 $M$ 推，与把输入按 $Q_W\subseteq Q_v$ 推前再施 $T$ 相同。$c_{r-1}$ 推为 $h_v^r$，在 $\mathcal C$ 到第二投影的泛纤维极大平面上度恰一。点类推为点类，故仍给 $\lambda$。没有将 $h_v^r$ 的系数错误地乘二。

## 四　整消元

将第三份各步用于本页数据。为明确范围，$\pi_{y*}$ 的核在射影丛基下由 $H^a\beta(y)$、$0\le a\le2r-2$ 给出。按第三节换基时，向余下的
$$
     H^a a_i(y)\quad(0\le a\le2r-1,\ 0\le i<2r),\qquad
                    T_W(c_j)\quad(j\in B_0)
$$
作坐标投影也是整同构。前一批恰对齐 $\widetilde X$ 中吹起余维 $2r+1$ 中心的例外位置各 $2r$ 份，后一批对齐 $U_j$。而 $\widetilde D$ 的吹起中心余维 $2r$，故以上整核经例外包含推前正是到 $D$ 推前的核，且没有关系。

比较这张核到需删除的各位置的投影矩阵，按第三份式 (3) 余下基元各给一个单位。刚才省去的两份 $T_W$ 只在所删 $U$ 档产生带 $\ell$ 的项。最高 $H^{2r}$ 项的余交公式用的是法丛 $L|_Z\otimes W$，余丛顶陈类为
$$
                        \sum_{a=0}^{2r}H^a\ell^{2r-a},
$$
故除来自 $X$ 的拉回外也只给带 $\ell$ 的修正。全部矩阵仍为 $1+N$，$N^{\dim Z+1}=0$，同样在乘任意试验簇后成立。按第三份第三节整消去，即得结论。
