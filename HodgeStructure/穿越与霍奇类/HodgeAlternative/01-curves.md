# 通过两份辅助模空间的曲线直接分离 $mEF/5$

本篇为[同一十九维族](../864-同一十九维族上全部扭曲的实际指数.md)上的另一项几何构造。沿[双平面曲线模空间](../HodgeTwo/07-pencils.md)及[无正交条件的比较](../HodgeTwo/10-any-class.md)的符号。取
$$
           X=M(w,5),\quad w=e_2,\qquad
           E=f_X,\quad F=\theta_X(5,w,0),
$$
允许按解扭约定同步改变 w 的符号。此时 $E,F$ 是 $U(5)$ 的两条本原迷向方向，配对允许为正负五。

取任一正整数 m 被五整除，$b\in h^\perp$ 为曲面上的整向量。用[第 08 份](../HodgeTwo/08-transfer.md)的整映射 $R_X$，以 $20R_X(b)\bmod 5m$ 的 $\mu_{5m}$ gerbe 作固定扭曲。下文给出两枚同扭代数虚类 $W_0,W_1$，满足

* 秩均为零，一陈均为 $mE$。
* 差 $W_1-W_0$ 的四次首项为
$$
                      \pm4\frac m5 EF+\lambda E^2 ,
                    \qquad \lambda\in\mathbb Z .
$$

差的首项与拓扑解扭的选择无关。特别地，m 为五幂时，在五处可取 $\frac m5 EF$ 本身，因为 $E^2$ 由光滑纤维给出同扭代表。这一步不需要 $b$ 与 w 正交。在这个五幂条件下，给定扭曲 $[\theta_X(0,l,0)/m]$ 时，按总符号选 $b\equiv\pm4^{-1}l\bmod m$ 即可。

## 一　曲线与同一个有限根

对 $t=0,1$ 取
$$
                b_t=b+t(m/5)w,\qquad Y_t=M(b_t,m).
$$
$Y_t$ 支撑超平面 $f_{Y_t}$ 与除子 $\theta_{Y_t}(m,b_t,0)$ 配对为 $\pm m$。将后者按交型给的整泛函取正负号后视为整六次霍奇类。用 [Mongardi–Ottem 定理 0.1](https://arxiv.org/pdf/1805.12019#page=1) 及光滑射影簇上的 Chow 移动引理，取实际曲线的带号和 $\Gamma_t$，使
$$
                         f_{Y_t}\cdot\Gamma_t=m ,
$$
且曲线不含整个落在奇异支撑曲线参数上的成分，并避开那里的有限组较坏参数的原像。可取全部较坏参数为双平面分支六次曲线的对偶曲线中非一般的有限点。一般切线给既约单节点曲线，切线的接触阶为二。每个纤维是整曲线的紧化 Picard，维数二。单节点情形的不可约性也可把它写成规范化曲线 Jacobian 上的 $\mathbb P^1$ 丛粘合两条边界截面后得到。若有曲线成分映到光滑基的一点，直接删掉，不影响上述次数。对每条剩余曲线取规范化，以下逐条操作再按原系数求和。

以 $\Gamma$ 表一条规范化曲线，$U\subset|h|$ 为光滑支撑开集，$\Gamma_U$ 是去掉有限点后的开曲线。它是仿射的，因为基曲线与判别曲线必相交。记
$$
                  i:X_\Gamma^o=X_U\times_U\Gamma_U\to X_U .
$$

在相对曲线上，取[共同扭曲传递公式](../HodgeTwo/10-any-class.md)中的两条普通代数线丛 $A,B_t$，即 X 侧通用线丛的十次幂与 $Y_t$ 侧通用线丛的 $2m$ 次幂。前者在两轮完全相同。它们的相交推前是 $X_\Gamma^o$ 上的一份普通线丛 $D_{\Gamma,t}$ 的除子类。该公式模 $5m$ 只剩
$$
                        c_1(D_{\Gamma,t})\equiv20i^*R_X(b_t),
$$
因为拉自 $\Gamma_U$ 的二次类为零。另一方面存在统一的 $\epsilon\in\{1,-1\}$ 使
$$
       R_X(b_t)-R_X(b)=\epsilon t\frac m5
                           (F-5\theta_X(1,0,0))+k_t E ,
                        \qquad k_t\in\mathbb Z .
$$
这是第 10 份式 (3)。由于 $i^*E=0$ 在二次上同调中，
$$
       D'_{\Gamma,t}=D_{\Gamma,t}\otimes
                             i^*\mathcal O_X(-4\epsilon mt F)
$$
的 Kummer 类正是 $20i^*R_X(b)\bmod 5m$。有限系数比较适用于此处的开集。沿两个 $\mu_{5m}$ gerbe 的带状等价转移根线丛，得到这份固定扭曲的一条权一代数线丛，其 $5m$ 次幂为 $D'_{\Gamma,t}$。

## 二　先把所有比较限制在有限个纤维之外

令 $\Sigma$ 为两轮所有基曲线与判别曲线的交的并，是有限集。令 $X^\circ$ 为从 X 去掉这些点的纤维。这里保留了其它奇异纤维。上面的 i 看作到 $X^\circ$ 的映射仍然适当，因为 $\Gamma_U$ 是 $\Gamma$ 在 $|h|\setminus\Sigma$ 上的基变换。将根线丛沿 i 推前，在 $X^\circ$ 上按带号曲线和相加，再取同扭凝聚延拓得到 $W_t$。

固定一份权一拓扑根，其 $5m$ 次幂一陈为 $20R_X(b)$。将上面的根线丛用它的逆解扭后，一陈为
$$
             c_1(D_{\Gamma,t})/(5m)
             -4\epsilon t i^*F/5 -4 i^*R_X(b)/m .
$$
用 Riemann–Roch 推前时，低次只另用到 $c_1(T_{X_\Gamma^o})$，而它为零，因为 $c_1(T_X)=0$，相对切丛公式里的其余两项都来自仿射曲线 $\Gamma_U$。因此秩为零，一陈按曲线求和后为 $mE$。四次陈特征按相同拓扑解扭读出，在 $X^\circ$ 上为
$$
   \operatorname{ch}_2(W_t)=
          \frac1{5m}\sum_\Gamma i_* c_1(D_{\Gamma,t})
                         -\frac{4\epsilon tm}5 EF-4E R_X(b) .        \tag{1}
$$
求和记号含原来的带号系数。这里可以用拓扑 Thom 推前先在有限 gerbe 上消去共同的拓扑根，再在普通 K 类上作 Riemann–Roch。

## 三　固定的入射三维簇消去所有曲线选择

写 $\mathcal C\subset S\times |h|$ 为通用入射曲线，$p:\mathcal C\to S$ 为 $\mathbb P^1$ 丛，$q:\mathcal C\to |h|$ 为曲线族。省略拉回记 $h,f$ 分别为曲面极化和基的超平面。令
$$
      \mathcal C_X=\mathcal C\times_{|h|}X,\qquad
      \mathcal C_\Gamma=\mathcal C\times_{|h|}\Gamma .
$$
在前者取 A 的一陈的代数循环闭包，记为 $\bar a$，每轮取同一份。在后者取 $B_t$ 的一陈闭包 $\bar b_\Gamma$。只需作维数分别为四和一的循环，不要求线丛本身越过奇点。向 $\mathcal C$ 作带号推前：
$$
                     z_t=\sum_\Gamma
                           (\mathcal C_\Gamma\to\mathcal C)_*
                                                 \bar b_\Gamma .
$$
因 $\mathcal C$ 是射影直线丛，四次有理霍奇类由曲面的点类及 $hf$ 张成，也由 $hf,f^2$ 张成。确实相对射影坐标 f 满足 $f^2-hf+h^2=0$。这由评价序列的秩二核给出。$q_* hf=2f$，$q_*f^2=0$。而 $B_t$ 沿曲线的次数为 $2m$，故 $q_* z_t=2m^2 f$。因此
$$
                       [z_t]=m^2 h f+c_t f^2,\qquad c_t\in\mathbb Q . \tag{2}
$$
这是整张 $\mathcal C$ 上的上同调比较，不在 Chow 群中用曲面零循环只由次数决定。

把 $\bar a$ 沿 $\mathcal C_X\to\mathcal C\times X$ 推前作为对应。它作用在 $[z_t]$ 上所得的四次类，限制到 $X^\circ$ 后，正是 (1) 求和号中的类。这里不能只在 $X_U$ 上比较后任意延拓。说明如下。

对每份 $\bar b_\Gamma$，用光滑 $\mathcal C$ 的对角作精细相交，再向 X 推前。精细相交的支撑落在
$\mathcal C_X\times_{\mathcal C}\mathcal C_\Gamma$。在 $X^\circ$ 上，此纤维积完整地位于光滑开集上。故相交就是在 $\mathcal C\times_{|h|}X_\Gamma^o$ 上拉回两条普通线丛再求交。具体地，$\mathcal C_X\to\mathcal C$ 在此处是光滑映射，故拉回对角的精细交在基本类上给纤维积基本类，随后与线丛相交可由 Chern 操作的相容性完成。适当推前与精细交相容，所以所得类既是对应作用，又是在 $X^\circ$ 上沿 i 推前的原始 Deligne 配对类。

对应作用于 $f^2$ 的值是 $E^2$ 的有理倍数，因为 $\mathcal C_X$ 上两份基类的拉回相同，可用投影公式把 $f^2$ 提到 X 侧。于是由 (2)，两轮的第一项只差 $E^2$ 的倍数。由 (1) 得
$$
          \operatorname{ch}_2(W_1-W_0)
                \equiv-4\epsilon(m/5)EF \quad\bmod\mathbb Q E^2
$$
在 $X^\circ$ 上成立。

补去的有限份纤维都不可约，表面基本类为 $E^2$ 的有理倍数。由支撑上同调或 Borel–Moore 同调的局部化序列，四次限制的核由这些表面类张成，二次限制单射。于是所求差在 X 上仍然满足上式，且一陈为零。由[四次整格](../866-从核的端同态取出不带分母的四次霍奇类.md)，差的首项在 $E^2,EF,F^2,C$ 基中取整值，所以剩下的 $E^2$ 系数实际为整数。这给出开头的结论。

这条办法只得到所写的一陈及四次类。它与[正交向量的两次构造](../874-五端两枚符号与两个相邻整数.md)独立，并不单独替代该份同时实现其它坐标的步骤。
