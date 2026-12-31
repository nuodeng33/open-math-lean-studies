# 一份真实三面消去和一次不可替换的取极限

[整连接的匹配定理](./01-bockstein-pfaffian.md)有一个例子，可以同时看见正向实现和过强版本的反例。复数系数环境中的簇取一张**非 CM 椭圆曲线** $E$ 的六次幂，删去一张光滑很丰沛除子。本文只把 $\mathbb Z/2$ 的各次常数扭转在贝蒂端视为相同，动机端保留权。证明为手证。

## 一　数据和结论

记 $S=E^2$，$X=S^3$。在 $E$ 的一次整上同调取辛基 $a,b$，满足 $ab=[0]$。将同一对分别置于 $S$ 的两处写作 $x,y$ 及 $s,t$。在 $S$ 上写
$$
       A=xs,\quad B=yt,\quad V=ys,\quad U_0=xt,\quad
       \eta=U_0-V,\quad z=U_0+V,\quad p=xyst.
$$
$xy$、$st$ 是两个点除子类，$\eta$ 是 Poincaré 类，等于按两变量加法拉回原点再减两个点除子。$p$ 是原点。取
$$
              h=8(xy+st)+5\eta,\qquad H=h_1+h_2+h_3.
$$
这里 $h$ 是 $3(xy+st)$ 再加五倍的加法拉回点类，所以很丰沛。令 $Y\in|H|$ 光滑，$U=X\setminus Y$，$j:U\to X$。记 $p_i,\eta_i$ 等为各位置的拉回，定义以下实际除子
$$
   g_{ij}=x_i y_j-y_i x_j,\quad
   l_{ij}=s_i t_j-t_i s_j,\quad
   r_{ij}=x_i t_j-y_i s_j .
$$
各式均为对应的 Poincaré 类，$r_{ii}=\eta_i$。下列循环和 $\sum_{\rm cyc}$ 均用 $(i,j,k)=(1,2,3),(2,3,1),(3,1,2)$。记
$$
        Z=r_{13}r_{32}r_{21}\in \mathrm{CH}^3(X),\qquad
        F=\sum_{\rm cyc} V_i\,g_{jk}l_{jk}
             \quad\text{在 }H^6(X,\mathbb Z/2).
$$
有限动机提升 $\widetilde F$ 是用同一式子在 $H_M^6(X,\mathbb Z/2(4))$ 计算，$V_i$ 用两个实际权一的 Kummer 输入之积，除子用其通常的权一循环类。下文同样约定其它带波浪线的式子。

**同时成立**
$$
 0\ne \beta_2(j^*\widetilde F)
       = j^*Z\cdot\{-1\}\quad\text{于 }\mathrm{CH}^4(U,1),
 \qquad
 j^*F\notin\operatorname{im}\big(\mathrm{CH}^3(U)/2
                              \longrightarrow H^6(U,\mathbb Z/2)\big).
 \tag{1}
$$
左式是整高阶 Chow 群的实际等式，在三面表述中给出整 tame symbol 消去的存在性，无需添加读数核元素。右式表明不能把这个等式强化为最低模数上的普通循环类等式。这里 $Z$ 是三个除子类的交积，未声称是单个不可约子簇。此例不提供一般霍奇猜想的反例。

## 二　一份有限恒等式

定义整代数类
$$
 T=39\sum_i p_i+\sum_{i<j} h_i h_j
                \in\mathrm{CH}^2(X),\qquad 2T=H^2.
$$
后一式直接在整 Chow 群成立。两个点除子、加法拉回的点除子，三者平方均为零，任取两者相乘得原点。故 $h^2=78p$。

在模二贝蒂端置
$$
 C=\sum_i p_i+\eta_1\eta_2+\sum_{\rm cyc}s_i y_j r_{ij}.
$$
则
$$
        F= Z+H C+T\sum_i V_i .                                     \tag{2}
$$
给出手验。全在模二外代数内，$g_{ij}l_{ij}=A_iB_j+B_iA_j+(U_0)_i V_j+V_i(U_0)_j$，$s_i y_j r_{ij}=A_iB_j+V_iV_j$，$H=\sum\eta_i$，$T=\sum p_i+\sum_{i<j}\eta_i\eta_j$。由 $\eta_i V_i=p_i$、$\eta_i A_i=\eta_i B_i=0$，可得
$$
\begin{aligned}
 F&=\sum_{\rm cyc} V_k(A_i B_j+B_i A_j),\\
 HC+T\sum V_i
   &=\eta_1\eta_2\eta_3+
     \sum_{\rm cyc}(\eta_k A_i B_j+\eta_k V_iV_j+\eta_i\eta_j V_k).
\end{aligned}
$$
将 $\eta=U_0+V$ 代回再相加恰好是三角积的八项
$$
     \prod_i(U_0)_i+\prod_i V_i+
          \sum_{\rm cyc}\big((U_0)_k A_iB_j+V_k B_i A_j\big).
$$
另有[逐项复算](./verify_open.py)，不使用任何外部软件包。

## 三　整系数端成立的理由

在提升 $\widetilde C$ 时，$\sum p_i+\eta_1\eta_2$ 先乘 $\tau_2$，则每项都是次数四、权三。令
$$
 \mathcal R=\widetilde F-\tau_2 Z-H\widetilde C-T\sum_i\widetilde V_i
             \quad\in H_M^6(X,\mathbb Z/2(4)).
$$
按 mod 2 在 Chow 中 $h_i=\eta_i$，$\bar T=\sum p_i+\sum_{i<j}\eta_i\eta_j$。将 $\mathcal R$ 的展开按具体涉及的 $S$ 位置分组。

* 三个位置全用的那些项各有六份椭圆一次输入。它们都属于[两个标记的同一张表](./01-bockstein-pfaffian.md)。$a,b$ 分别是某组固定幺模辛对的交替型读数，实位顺序任意。由 (2) 的三位置 Künneth 分量及该定理，这一组的整连接为零。
* 只用两处的项，分别由相应的 $E^4$ 拉回。贝蒂次数为六，每个 $S$ 至多贡献四次，故不同的二元位置集之间以及与前三位置组之间均不会混淆。每组的贝蒂像均为零。权为四已不小于 $E^4$ 维数，故有限比较直接给出这组的动机类为零。只用一处的项同理。

因而 $\beta_2\mathcal R=0$。限制至 $U$，$H$ 是平凡线丛的类，从而 $H\widetilde C$ 消失。此时 $2j^*T=0$。标记 $V_i$ 有从同一整辛基得到的相容模四提升，因此
$$
     \beta_2\widetilde V_i=2\beta_4\widetilde V_i^{(4)},\qquad
     j^*T\cdot\beta_2(j^*\widetilde V_i)=0 .
$$
注意这里使用同一乘积的一项已被二杀掉，另一项可以除以二。故 $\beta_2(j^*\widetilde F)=j^*Z\cdot\{-1\}$。按 [Colliot-Thélène–Schreieder 第 5 节](https://arxiv.org/pdf/2605.22494#page=23) 的 coniveau 谱序列，总度七、权四的 $\mathrm{CH}^4(U,1)$ 由余维三的有理函数闭表模余维二上整 $K_2^M$ 留数给出。这正是一份真正的整消去。此处没有枚举整边界的每一张支撑和函数，存在性由群中的等式给出。

## 四　非零与不能只看模二

类 $z_1 A_2 B_3$ 与 $H$ 相乘为零，在每槽内直接计算即可。其 Poincaré 对偶整六周期能提升到 $U$。确实 $H_6(X)\to H_4(Y)$ 接推回 $H_4(X)$ 为与 $H$ 帽乘，后一个映射由整弱 Lefschetz 为同构。该周期与 $F$ 模二配对为一。若 $\beta_2(j^*\widetilde F)$ 为零，有限代表会来自整动机类。次数六、权四，开集上权至多七，按[上一页第二节](./01-bockstein-pfaffian.md)整动机类只能给出挠的整 $\ell$ 进读数，与周期配对为零，矛盾。

若 $j^*F$ 是实际代数循环的模二类，把循环闭包取回 $X$，得整代数类 $Z'$。由 Gysin 与 $H^4(X,\mathbb F_2)\simeq H^4(Y,\mathbb F_2)$，
$$
               F=\bar Z'+H c \quad\bmod2,\qquad
               HF=H\bar Z' .
$$
第二式用了 $H^2=2T$。非 CM 的 $E$ 使所有有理霍奇类都由对角 $\mathrm{SL}_2$ 固定。简证如下。其霍奇群在 $\mathrm{SL}_2$ 内，含实紧圆。李代数模这个圆的李代数是二维不可约实圆表示。若连通霍奇群真小，只能是一维环面，其有理中心化子在 $\operatorname{End}(H^1)$ 中维数至少二，与非 CM 矛盾。整代数类因此由整剪切 $b\mapsto b+a$ 固定，模二也固定。可是
$$
   HF=\sum_{\rm cyc}p_i (A_jB_k+B_jA_k)
$$
在这个剪切后相差 $\sum_{i,j,k\ {\rm 互异}}p_i A_j\eta_k$。这是十二个不同的外代数基单项，非零。右边 $H\bar Z'$ 不变，矛盾。

给出区分两种读数的另一方式。$T|_U\cdot\sum_i V_i$ 是二挠整贝蒂类的约化。它在 $H^6(U,\mathbb Z/2)$ 中确实非零，进入 $\mathbb Q_2/\mathbb Z_2$ 系数时却消失。于是本例在模四已给出 $2j^*F=2j^*Z\bmod4$，在模二上即使换任意代数候选仍然失败。这项失效来自开补的整挠，在原光滑射影 $E^6$ 的整上同调中没有这种挠。
