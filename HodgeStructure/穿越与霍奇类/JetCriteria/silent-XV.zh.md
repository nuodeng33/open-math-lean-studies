# 仅一枚单支尖点，任何指定的首检阶都可精确达到

沿 [silent-XIV](./silent-XIV.zh.md) 的 $a\ge2,s=a-1$ 以及所选有限 $M$、正整数权 $E_i$。记 $P=k[[x_1,\ldots,x_N]]$，$I,F,\mathcal E$ 同前页。引入形式二次代数
$$
              P'=P[t]/(t^2-F).
$$
它在 $P$ 上自由基为 $1,t$。沿 $w=z^2,\ x_i=w^{E_i}$、$t=z^h\sqrt{U(z^2)}$ 取到 $k[[z]]$ 的代入。因 $P$ 的像全为偶级数，$t$ 的像为非零奇级数，由 XIV 式 (2)，
$$
                   \ker(P'\to k[[z]])\subseteq\mathfrak m^M P'.     \tag{1}
$$
曲线 $C$ 的完成局部环 $R$ 是 $k[[x,y]]$ 在 $x_i=w^{E_i},\ y_j=tg_j(x)$ 下的像。沿正规化 $k[[z]]$ 的函数 $tF^s$ 模 $R$ 给出 $\eta\in H^1(C,\mathcal O_C)$。

**定理。** 该曲线约化、不可约、射影、有理，正规化为同胚，只有一枚单支奇点。恰有
$$
   \eta\in\operatorname{im}\big[H^1(D(C)/F^j)\to H^1(\mathcal O_C)\big]
                     \quad\Longleftrightarrow\quad j\le a .
$$
已知充分性，下面排除 $j=a+1$。这里幂级数只用来取得任何代数提升的必要条件。

## 一　如果有更高一级的提升

设有该提升，写
$$
                    J=\ker(k[[x,y]]\to R).
$$
则存在一份形式环境一形式 $\omega$ 满足
$$
        d\omega\in J^{a-1}\Omega^2,\qquad
        \omega|_{k[[z]]}=dH,\qquad H\equiv tF^s\pmod R .             \tag{2}
$$
幂级数一律用连续微分。说明必要性。沿 XIII 的 étale 图取实际仿射奇点邻域，其中 $x_i,y_j$ 均为正则函数。按 IX 的同伦纤维比较，$\eta$ 可在该图上使用选定的分支函数模类，因全局正规化为 $\mathbf P^1$，一次截断上同调为零，歧义常数可吸收。用这批函数和任意额外有限个生成元将该图嵌入光滑仿射空间。用 Bhatt 推论 4.27 的保滤过箭头到普通无穷小截断，如 V 第一节，有一份环境一形式，其微分含嵌入理想的 $a-1$ 次幂，且沿正规化取一份补差原函数。投到零形式时该原函数在正规化函数模原环中正是 $tF^s$。最后在完成环中把额外坐标以 $x,y$ 的幂级数提升，在环境形式上作此代入。全部关系都送入 $J$，沿正规化仍为同一形式，故得 (2)。

## 二　只对额外坐标作径向收缩

在环境 $k[[x,y]]$ 上用同伦 $y\mapsto v y$，$x$ 不动，$0\le v\le1$。将拉回的微分形式中 $dv$ 项按 $v$ 从零到一积分，记为 $\mathcal R$。逐次幂级数系数只须作多项式积分。于是
$$
            \omega=\omega|_{y=0}+d(\mathcal R\omega)+\mathcal R(d\omega).
                                                                    \tag{3}
$$
其中第一项视为仅用 $x$ 的形式。$\mathcal R\omega$ 是环境函数，沿曲线限制仍在 $R$。把 (3) 在正规化上取奇部，即对 $z\mapsto-z$ 反号的分量。首项只含 $x$，奇部为零。因 $R=R_0\oplus tIR_0$，减去 $\mathcal R\omega$ 后的原函数奇部恰可写为 $tG(x)$，其中
$$
                              G\equiv F^s\pmod I .                  \tag{4}
$$

在 $P'$ 上取导子
$$
             \mathcal V|_P=2F\mathcal E,\qquad \mathcal V(t)=t\mathcal E F.
$$
这与 $t^2=F$ 相容，也与正规化上的 $Fz\,d/dz$ 相容，因为 $x_i=z^{2E_i}$。因此 $d(tG)$ 在该向量场上的值就是
$$
                    t(2F\mathcal E G+G\,\mathcal E F)
                              =t\mathscr L_E G .                    \tag{5}
$$

## 三　每个环境关系至少付出一枚 $F$

在 $P'$ 内使用 $y_j=v t g_j$ 代入。任意 $r\in J$ 都有
$$
                    r(x,vtg)\in (F,\mathfrak m^M)P'                \tag{6}
$$
按 $v$ 的各系数理解。确实 $y$ 总次至少二的项已经含 $F$。余下恰为 $r_0(x)+vt r_1(x)$。取 $v=1$，由 (1) 及 $r\in J$，整份落入 $\mathfrak m^M P'$，所以 $r_0,r_1\in (F,\mathfrak m^M)$，得证。

在 (3) 末项算 (5) 的同一取值，等价于将 $d\omega$ 沿 $y=vtg$ 拉回后代入 $(\partial_v,\mathcal V)$ 再积分。每个二形式系数按 (2)、(6) 落入
$$
                         (F^{a-1},\mathfrak m^M)P' .
$$
此外每枚二形式的两个槽提供**额外一份** $F$。第一槽只能取 $dy_j$ 给 $t g_j$；第二槽若用 $dx_i$，值本身含 $F$。若用 $dy_i$，值为
$$
                 vt\big(g_i\mathcal E F+2F\mathcal E g_i\big),
$$
它与第一槽的乘积又含 $t^2=F$。换位不影响此界。因此积分所得仍在 $(F^a,\mathfrak m^M)P'$，取奇部亦然。

由 (3) 与 (5)，它的奇部沿实际正规化等于 $t\mathscr L_EG$。再用 (1) 即得
$$
                       \mathscr L_E G\in (F^a)+\mathfrak m^M .
$$
根据 XIV 选权时的有限判据，这强制 $G\in I$。但 (4) 使 $G\equiv F^{a-1}\notin I$，矛盾。定理得证。

## 四　对任意原簇的含义

同 silent-IV，给任意 $X,p$ 和非零 $b\in V^p$，可取 $X\times C$ 上的整类，在 $X\times\mathbf P^1$ 上为整零。其负循环中唯一非零的权 $p+1$，在
$$
      H^{2p+2}\big(F^{p+1}D(X\times C)/F^{p+j}D(X\times C)\big)
$$
中当且仅当 $j\ge a+1$ 非零，配对恢复 $b$ 的读数。于是即使把参数限定为**正规化是共用的一张射影直线，只在一枚无穷小邻域处改动局部环**，也不能给出统一有限截断恢复全部这样的整类。在此结论中，原簇可以固定。普通陈特征看不见这项信息，完整的几何负循环类能看见。这里没有制造贝蒂有理非代数霍奇类。
