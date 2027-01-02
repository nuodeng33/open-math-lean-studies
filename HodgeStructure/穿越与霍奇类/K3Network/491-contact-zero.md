# 允许整行向量为零。先在整 Chow 群上列一张分拆表

沿主册 W1759–1767。$Q=Q^{2r}$，$r\ge1$，令 $\lambda_\pm$ 为两族极大平面，$\eta=\lambda_+-\lambda_-$，$h$ 为超平面。给任意复射影概形 $X$、线丛 $L$、截面 $v\in H^0(X,L\otimes V)$，写
$$
     D=\{B(v,y)=0\}\subset X\times Q,\qquad
        \Delta=(q(v)=0),\qquad Z=(v=0)\subset\Delta .
$$
所有 Chow 群用维数下标、整系数。保留整个 $Z$，不假定它的余维和光滑性。取
$$
      \pi:X'=\operatorname{Bl}_Z X\to X,\qquad
                E=\pi^{-1}Z,\qquad L'=\pi^*L(-E) .
$$
$E$ 为有效 Cartier 除子。通用逆像理想在吹起上可逆，含于 $Z$ 的整分量无需另加到吹起。把拉回的 $v$ 除去这一次例外因子，得处处非零的截面 $v'$ 及态射 $d=[v']:X'\to\mathbf P(V)$。置
$$
  \Delta'=d^{-1}(Q),\qquad F=E\cap\Delta',\qquad
    i:E\hookrightarrow X',\quad i':F\hookrightarrow\Delta',
     \quad p:E\to Z,\quad p'=p|_F.
$$

令 $D'$ 为 $v'$ 的关联，$D'_E$ 为其在 $E$ 上的限制。二者各自都可用 W1764–66 的整分拆。以下将它们各自分拆，再列出通往 $Z\times Q$ 的整矩阵，下一份计算最后一行的核。

## 一　原 Chow 群是三组箭头各自的余核

有三行右正合列，所有箭头从左到右：
$$
\begin{array}{rrrrrrr}
  \mathrm{CH}_k(D'_E)&\to&
     \mathrm{CH}_k(D')\oplus\mathrm{CH}_k(Z\times Q)&\to&
                       \mathrm{CH}_k(D)&\to&0,\\
  \mathrm{CH}_s(E)&\to&
     \mathrm{CH}_s(X')\oplus\mathrm{CH}_s(Z)&\to&
                       \mathrm{CH}_s(X)&\to&0,\\
  \mathrm{CH}_s(F)&\to&
     \mathrm{CH}_s(\Delta')\oplus\mathrm{CH}_s(Z)&\to&
                       \mathrm{CH}_s(\Delta)&\to&0 .
\end{array}
$$
各行第一箭头取两支适当推前，第二支带负号。第二箭头为两支适当推前之和。无需断言 $D'$ 或 $\Delta'$ 是下方的吹起。只用 $D'\to D$ 等在右侧第二支的补集上为同构，且左侧为该第二支的全逆像。

具体地，给右侧不可约子簇，含在第二支就直接提升，否则取第一支上按补集同构的严格变换。对每个有理等价生成关系同样可在对应提升上取同一有理函数的主除子，适当推下还原此关系，故模有理等价的核可先调到按循环推为零。
这时第一支循环只在左侧闭集上有支撑，第二支正是它向该支推前的负数。便得以上各行正合。

## 二　两支分别用系数一的基

采用 W1764 的
$$
  a_j=\begin{cases}
     h^j&0\le j<r,\\
     h^{j-r}\lambda_+&r\le j<2r,
  \end{cases}\qquad b_j=a_{2r-1-j}.
$$
对 $D'_E$ 用 $B_j$、$T$ 记 W1764 给出的正向映射。写各分拆系数为
$$
 u_j\in\mathrm{CH}_{k-j}(E)\quad(0\le j<2r),\qquad
         t\in\mathrm{CH}_{k-r}(F).
$$
向 $D'$ 推前时，因 $B_j,T$ 与底上适当推前相容，各坐标正是 $i_*u_j,i'_*t$。同一张旗标上的 $\rho$ 在两处都取同一个。

在 $Z\times Q$ 上按投影至 $Z$ 的推前，采用以下坐标。以下省略各自的拉回。记 $a_{2r}=[\mathrm{pt}]$。
$$
        A_j=\operatorname{pr}_{Z*}(a_j\cap-)\quad(0\le j<2r),\qquad
        R=\operatorname{pr}_{Z*}(\eta\cap-),\qquad
        A_{2r}=\operatorname{pr}_{Z*}([\mathrm{pt}]\cap-) .
$$
这是整坐标同构。中次两枚 $a_r=\lambda_+$ 与 $\eta$ 的基变换行列式绝对值为一，其余均用各次本原生成元。整分解在任意底上成立，可用 $Q$ 的胞腔逐层局部化得外积生成、各次数的对偶基得单射。最后坐标的单独逆像为 $u\times[Q]$，其中 $u\in\mathrm{CH}_{k-2r}(Z)$。

## 三　第二支上整矩阵的所有项

记 $\ell'=c_1(L')$，在各闭位置仍记同名。忽略第二支的公共负号。对 $B_i u_i$ 的相应坐标是
$$
 \begin{aligned}
     A_j &=\delta_{ji}p_*u_i+\delta_{j,i+1} c_i p_*(\ell'\cap u_i)
                       &&(0\le j\le2r),\\
     R&=\delta_{i,r-1}c_*p_*(\ell'\cap u_i).
 \end{aligned}                                                        \tag{1}
$$
这里 $c_i=\int_Q a_{i+1}b_i,\ c_*=\int_Q\eta b_{r-1}$。确实在 $E\times Q$ 中先取相应项即乘 $b_i(h+\ell')$，再投影，立即得到 (1)，用了 $\eta h=0$。逐个不可约底测试同样成立，因在该底上仍为逐纤维真 Cartier 截面。

对 $Tt$ 有
$$
   \begin{aligned}
     R&=p'_*t,\qquad A_j=0 &&(j<r),\\
     A_j&=d_j p'_*\big((\ell')^{j-r}\cap t\big)
                                           &&(r\le j<2r),\\
     A_{2r}&=p'_*\big(d^*\theta\cap t\big).
   \end{aligned}                                                       \tag{2}
$$
其中 $\theta\in\mathrm{CH}^r(Q)$，$d_j\in\mathbf Z$，$d_r=1$。这里 $d$ 在 $F$ 上值在 $Q$。为见 (2)，先在通用第一变量 $x\in Q$ 上用平面旗标及其平面丛取 $T[Q]$，再在第二变量 $y$ 上乘所示 $a_j$ 或 $\eta$，向 $x$ 推前。这给出余维 $j-r$ 或零的运作类，与任意换底相容。因旗标及平面丛向底均光滑适当，该说法可具体用换底态射的图作精细交，先平坦拉回、与各运作类相乘再推前，按相容性在换底之后直接作用到原底测试循环上。低于中次的非负档都是超平面幂的整倍数，最高剩下一枚 $\theta$。按所选极大平面的符号，$\eta$ 的次数是一，$\lambda_+$ 的次数也是一（$r$ 偶选正族，$r$ 奇选负族）。这证明 (2)。
