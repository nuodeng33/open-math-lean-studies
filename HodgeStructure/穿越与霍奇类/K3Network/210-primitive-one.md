# 极一般二次 K3 的单槽上，一阶以内的全闭链都没有超越分量

取极一般二次极化的复 K3 曲面 $S$，丰沛生成元 $H$，超越二次片 $T=H^\perp$。$F$ 为任意实际丛。沿 [209](./209-chain-products.md) 取 $B=\mathcal A^{0,*}(S,\operatorname{End}F)$，$A=H^0(B)$。本页证明
$$
     x\in C(B)_{\le1}\text{ 为闭链}
           \quad\Longrightarrow\quad
     \left(\sum_p[\Phi_p(x)]\right)\big|_T=0 .                       \tag{1}
$$
右侧表示取总二次上同调后投到超越片，**不要求输入有理**。这里要专门处理全纯二次项，仅有 [204](./204-hochschild-probe.md) 的一次循环还不够。

## 一　可以同时移动哪些数据

对下文有限多个普通全纯箭头 $a\in A$，可连同 $F$ 一起放入一份光滑局部族 $\mathcal S\to B_0$ 上，给出实际丛 $\mathcal F$ 和全纯箭头，并使底在所给点上覆盖全部极化的一阶变形。取在有理数代数闭包上定义的六次式通用光滑开部。极一般处可在泛点上考虑，丛及有限枚全纯箭头由 GAGA 代数化，再降到通用函数域的有限生成扩张，铺展到一份占优模型上。在对应的几何泛点处到原底光滑，因为特征零，故可缩小到上述局部族。若直接使用极化模空间的极一般点，也可先取覆盖它的极一般六次式表示。

由 [K3 局部 Torelli 定理](https://www.math.uni-bonn.de/people/huybrech/K3Global.pdf#page=107)，沿该族的 $(1,0)$ 切向微分使一枚非零全纯二次形式的周期变化在 $T^{1,1}$ 中张满。这里全体六次式确实给足极化方向。邻近极化变形上 $H$ 的三份截面可延拓并保持无基点，所给有限二次态射仍是双平面，分歧在平面六次式内变化。也可直接由 $H^1(H)=0$ 及二盖的迹分裂在一阶做这步。

在 $\mathcal F$ 上选取度量，$\nabla$ 用总空间上的 Chern 联络的 $(1,0)$ 部。限制到中心纤维的**全纯微分仍允许底方向**，反全纯微分只取纤维方向。此时保留 $d\nabla a=R a-a R$，其中 $d=\bar\partial_S$。对普通全纯箭头的 $\nabla a$ 是在总空间上取后再限，不需要对任意光滑的变形数据选出沿底的导数。此前 209 中的联络可先取这样的限制，因为最初的几何类不依赖联络。若要求 (1) 对既定度量，也可把该度量光滑地延到族上。

单槽过滤一次的词中，至多一枚字母在 $A$ 外，这枚字母或者是光滑的 $(0,0)$ 形式，或者是 $d$ 闭的 $(0,1)$ 形式。于是总链次数至多一，根本没有 $(0,2)$ 分量。

## 二　沿 $(1,1)$ 检查

总链次数零时只需长度零及一。把 $a[\eta]$ 换成 $\eta[a]$，其中 $a\in A$、$\eta$ 为闭一次形式。二者在 209 的符号下有同一边界，且在 $\Phi_1$ 中只差一枚 $\partial$ 正合项。因两份总代表都闭，紧 Kähler 上的 $\partial\bar\partial$ 引理保证类不变。

于是写成 $h+\sum \eta[a]$，其中 $d h=\sum(a\eta-\eta a)$。取上面允许底方向的
$$
                  \operatorname{tr}\left(hR+\sum\eta\nabla a\right).
$$
它对 $d$ 闭，仍由 $d\nabla a=[R,a]$ 得到。因此原类从 $H^1(S,\Omega^1_{\mathcal S}|_S)$ 来。相对微分正合列的连接，即与每个 Kodaira–Spencer 类的杯缩积，必须为零。局部取切向提升再在交叠上相减就给出这一连接公式。将结果与全纯二次形式配对，由第一节的周期满秩及原始 $(1,1)$ 上交型非退化，原类的超越部分必为零。

## 三　全纯二次形式需要多保留一个对称误差

现在取总链次数负二。写闭链为 $x_2+x_3$，其中 $x_2$ 的词长二，三枚字母都是零次且至多一个不在 $A$ 内；$x_3$ 的词长三，四枚字母中恰一枚是闭一次形式，余下皆在 $A$。有
$$
                    b x_2=0,\qquad d_{\rm int}x_2+b x_3=0 .
$$
将 $x_2$ 每个词内可能不全纯的那一枚循环移到首位，得到 $y_2$。可先在零次空间中固定 $A$ 的线性补，按此分开，全在 $A$ 内的词不动。类似将 $x_3$ 的一次字母移到首位，得到 $y_3$。两次都用正号。则
$$
 d_{\rm int}y_2+b y_3=0,\qquad
                b y_2\in\operatorname{Sym}^2 A\ \subset A\otimes A .    \tag{2}
$$

第一式可把原等式中带一次字母的长二词按该字母位置 $h=0,1,2$ 乘 $(-1)^h$ 后移至首位。对内部微分该号抵掉求导时的 $(-1)^h$；对 $b x_3$，若原循环从一次字母起读为 $\eta,a,b',c$，在所有四个起始位置都得到
$$
       (\eta a)[b'|c]-\eta[ab'|c]+\eta[a|b' c]-(c\eta)[a|b'].
$$
第二式因零次长二词转一次的边界差是对称张量。具体 $b(u[v|w]-v[w|u])=u[vw]+(vw)[u]-(wu)[v]-v[wu]$。而 $b y_2$ 已在 $B^0\otimes A$ 中，故对称性强迫它在 $A\otimes A$ 中。

在原纤维上，$\Phi_2(y_2)$ 与 $\Phi_2(x_2)$ 只差 $\partial$ 正合项，因为 $\nabla^2=0$，可逐次对
$\operatorname{tr}(u\nabla v\wedge\nabla w)$ 分部积分。但不先声称 $\Phi_2(y_2)$ 单独全纯。


## 四　乘法不能随意当作常值，校正项仍是一阶的 $(1,1)$ 闭链

选 $A$ 的一组基一起铺展，并将所有箭头按常系数线性提升，记为 $\widetilde a$。写 $b y_2=\sum(a[b]+b[a])$，其中字母 $a,b\in A$。取
$$
 C=\tfrac12\sum(\widetilde a\widetilde b+\widetilde b\widetilde a),
 \qquad \Omega=\operatorname{tr}(C R),\qquad
 \rho=\tfrac12\sum_{u[a|b]\text{ 在 }y_2}
                            \operatorname{tr}(u\nabla\widetilde a\wedge\nabla\widetilde b).
$$
$\Omega$ 在邻近族上定义，$\rho$ 只先在 $S$ 上取值于 $\Omega^2_{\mathcal S}|_S$。对一枚底切向 $\xi$，用沿底的普通导数定义
$$
       \kappa(a,b)=
            \partial_\xi(\widetilde a\widetilde b-\widetilde{ab})|_S
                                  \in A .
$$
括号中在整张中心纤维取零，故此式无需对总丛选择额外联络，且由结合律有
$$
          a\kappa(b,c)-\kappa(ab,c)+\kappa(a,bc)-\kappa(a,b)c=0.
$$
不能预设 $\kappa$ 恒为零。

将全纯微分保留至沿底一次，底方向的形式一律放在最前。在中心纤维有
$$
          d\rho-\partial_{\mathcal S}\Omega =
                       \sum_\xi d t_\xi\wedge \Delta_\xi
                              \quad\bmod\text{两份底微分},            \tag{3}
$$
其中用一组切向及对偶余切基，反全纯微分只取纤维方向。每一份 $\Delta_\xi$ 是第二节的闭链读数，具体为
$$
 \begin{aligned}
 h_\xi&=\tfrac12\sum_{y_2}(u\kappa(a,b)+\kappa(a,b)u),\\
 z_\xi&=\tfrac12\sum_{\eta[a|b|c]\text{ 在 }y_3}
                \big((\eta\kappa(a,b))[c]+(\kappa(b,c)\eta)[a]\big),\\
 \Delta_\xi&=\Phi_1(h_\xi+z_\xi).
 \end{aligned}
$$
最后一行只用纤维联络。

核对如下。仍按 209 式 (1) 对各个非首字母作全纯微分，但总是对所选线性提升求导。由于 $b y_2$ 对称及 Bianchi 恒等式，其第 2 项读数正为 $\partial_{\mathcal S}\operatorname{tr}(CR)$。在计算 $d\rho$ 时，对每个 $u[a|b]$，乘法项应使用 $\nabla(\widetilde a\widetilde b)$，而 $b y_2$ 用的是 $\nabla\widetilde{ab}$。因此还要添加
$\operatorname{tr}(u(R\kappa+\kappa R))/2$
这一份沿 $\xi$ 的误差，正是 $h_\xi$ 项。

内部微分项按 (2) 要对 $-b y_3$ 取相同读数。对一个 $\eta[a|b|c]$，若在 $b y_3$ 的中间两项用提升的乘积求导，四项按 Leibniz 规则相消。改回线性提升后，$b y_3$ 余下
$$
 \frac12\operatorname{tr}
  \big(\eta\,(dt_\xi\,\kappa(a,b)\wedge\nabla c
                         -\nabla a\wedge dt_\xi\,\kappa(b,c))\big)
$$
对各切向之和。取负并将 $dt_\xi$ 提到最前，恰给 $z_\xi$ 的两项。这证明 (3)。

最后把 (2) 的 $d_{\rm int} y_2=-b y_3$ 分别代入 $h_\xi$ 两个求和。对第一和，由 $\kappa$ 的结合律关系得到
$$
       \sum_{y_2}(du)\kappa(a,b)
               =\sum_{y_3}\big(c\eta\kappa(a,b)-\eta\kappa(a,b)c\big).
$$
第二和同理给
$\sum_{y_3}(a\kappa(b,c)\eta-\kappa(b,c)\eta a)$。
故 $d h_\xi+b z_\xi=0$。第二节适用，$\Delta_\xi$ 的 Dolbeault 类均只在极化线上。

## 五　用变动的原始 $(1,1)$ 形式消去全纯二次项

将 $\rho$ 延成邻近总空间一份光滑 $(2,0)$ 形式，不须在附近有 (3)。取局部光滑变化的原始调和 $(1,1)$ 形式 $\zeta_t$，将其光滑地延为总空间的 $(1,1)$ 形式 $\zeta$。记 $d_{\rm tot}$ 为外微分，令 $\beta=\rho-\Omega$。在每一邻近纤维 $S_t$ 上
$$
                         \int_{S_t}\beta\wedge\zeta_t=0 .             \tag{4}
$$

确实 $\rho$ 由双次数已消去，$\Omega|_{S_t}$ 为普通全纯自同态的插入迹，Dolbeault 类代数。Picard 数一的纤维稠密，在这些纤维上只剩极化方向，再用连续性。$\bar\partial_{\mathcal S}\Omega=0$。由 (3) 沿中心纤维完全限制的零底次部分，$\beta|_S$ 对外微分闭，因为 $\partial\rho|_S$ 在曲面上为零。

取 $\xi$ 的任一光滑 $(1,0)$ 提升 $v$，用 Cartan 公式对 (4) 求导，得到
$$
 0=\int_S (\iota_v d_{\rm tot}\beta)|_S\wedge\zeta_0
                +\int_S\beta|_S\wedge(\iota_v d_{\rm tot}\zeta)|_S .
$$
这里两份原形式沿中心纤维都闭，故收缩后只留上式。第一项中 $(3,0)$ 的 $\partial\rho$ 收缩后仍因型而消去，余项按 (3) 为 $\Delta_\xi$ 同 $\zeta_0$ 的配对，故为零。第二项里 $(\iota_v d_{\rm tot}\zeta)|_S$ 是 Gauss–Manin 导数的闭代表。$\beta|_S$ 的调和投影由全纯二次项 $[\Phi_2(x_2)]$ 和一份极化方向组成，因从 $x_2$ 到 $y_2$ 只差 $\partial$ 正合，$\Omega|_S$ 的调和投影代数。极化与 $\zeta_t$ 始终正交，故其与导数的配对为零。

这说明 $[\Phi_2(x_2)]$ 与所有这些导数配对为零。若该全纯二次项非零，将它延成邻近的全纯二次方向，微分它与 $\zeta_t$ 的正交关系，即知其周期微分在原始 $(1,1)$ 上全为零，违反第一节。故它必为零。这就证明 (1)。
