# 允许任意约化射影参数时，所有复输入的最低长度用曲面像精确计算

工作手证。沿主册 1370–1372，保留同一张尖点曲线 $C_*$、读数 $\mathrm r$、同一份整 $K_0$ 类、各批整个平方零变量环 $D_b$ 上严格驻定，以及半正规化概形纤维长度 $L$。记
$$
          V=\bigoplus_p V_X^p,\qquad
          B=\bigoplus_p B^{p,p}(X),\qquad
          A=\bigoplus_p A^p_{\mathbb C}(X).
$$

**工作定理。** 对任意有限多批 $v_{bi}\in V$，无论是否贝蒂有理，当参数可取任意约化射影概形时，以 $E$ 表示所有 $v_{bi}$ 在 $V/(V\cap B)$ 中的像 $\bar v_{bi}$ 的张成，均有
$$
  \boxed{\quad
    \min L=\sum_{j\ge0}\dim_{\mathbb C} P_j,\qquad
    P_0=\mathbb C,\quad
    P_j=\operatorname{span}
      \left\{\prod_{i\in I}\bar v_{bi}:\ |I|=j,\ I\subset\{1,\ldots,r_b\}
                           \right\}\subset\operatorname{Sym}^j E .
     \quad}                                                         \tag{1}
$$
可同时取到每阶切向下界。若有任一输入在 $V$ 外，仍然不可实现。特别，当只要求光滑射影参数而允许任选整虚类时，单份输入可达的全部空间恰为 $V\cap B$。以下给出需要的光滑参数。这部分不能通常再要求有理支配。

## 一　一份曲面输入可以取光滑点集参数

令 $Y$ 为光滑连通复射影曲面，$u\in V_Y^1$。记 $o\in C_*$ 为尖点。主册 1370 取
$$
          \eta=\partial(s)\in H^1(C_*,\mathcal O),\qquad
          \rho:\mathbf P^1\to C_* .
$$
得到 $x\in K_0(Y\times C_*)$，普通陈特征在第二次以外全零，且
$$
                 (1\otimes\mathrm r)\operatorname{ch}_2^{(1,1)}(x)=u.
$$
这里及下文的 $(1,1)$ 上标是两因子的形式次数和上同调次数配额。

取很丰沛外积线丛 $M=H\boxtimes L$。对这份 $x$ 直接作 [176](./176-fixed-rank.md) 后半的两次降秩，$l=3$，不再作 Adams 运算。得 $Y\times C_*$ 上一份秩三丛 $P$，满足
$$
                 [P]=6M^v-3+M^{u_0+v}x
$$
其中 $u_0,v$ 为正整数。因此对 $G=P\otimes M^d$，
$$
                c_2(G)=-\operatorname{ch}_2(x)
                              +\text{外积线丛陈类的多项式}.
$$
这用 $\operatorname{ch}_0(x)=\operatorname{ch}_1(x)=0$ 及 $c_2=c_1^2/2-\operatorname{ch}_2$。取 $d$ 充分大，依 [175](./175-smooth-hilbert.md) 在 $o$ 上取两枚一般截面，提升到整张参数曲线。秩亏一的中心位置是光滑有限点集。秩亏二处为空。邻域内给出平坦的零维子概形族，延至整条曲线后为
$$
            g:C_*\to R=\operatorname{Hilb}^m(Y),\qquad
            \mathcal U=\mathcal O_{\mathscr Z}\ \text{于 }Y\times R .
$$
可取含像的连通分量。$R$ 射影且光滑，用 [Fogarty 定理 2.4](https://pi.math.cornell.edu/~mike/7670-fa20/references/fogarty-1968.pdf#page=7)。普遍点集在 $Y\times R$ 中余维二，所以 $\operatorname{ch}_0(\mathcal U)=\operatorname{ch}_1(\mathcal U)=0$。其第二陈特征由普通循环类给出。

由 175 的关联 Koszul 计算，$o$ 邻域上结构层的全局完美延拓可选到第二陈特征等于 $c_2(G)$。其与 $g^*\mathcal U$ 的差仅在远离 $o$ 的有限点支撑。此处拉回忘写 $Y$ 上的恒等。按 [171](./171-pole-hilbert.md) 的局部化，在第二陈特征取 $\mathrm r$ 后差只给 $A^1_{\mathbb C}(Y)$，外积项亦然。故
$$
           (1\otimes\mathrm r)\operatorname{ch}_2^{(1,1)}(g^*\mathcal U)
                             \equiv -u\pmod {A^1_{\mathbb C}(Y)} .   \tag{2}
$$
不能把远处的 $\mathrm r$ 一律当成零；后面将校正全部代数项。

## 二　经任一曲面对应转回原簇，保留指定的整数系数

给 $\Gamma\in CH^{p+1}(Y\times X)_{\mathbb Q}$，$p\ge1$。取 $a\ge1$ 使 $a\Gamma$ 来自整循环。取整虚类 $F\in K_0(Y\times X)$，其普通陈特征在 $p+1$ 以下为零，第 $p+1$ 项为 $a[\Gamma]$。直接对各分量取解消的结构层推前，再按整重数组合即可，用光滑源靶的 Grothendieck–Riemann–Roch。

在光滑射影的 $X\times R$ 上取整类
$$
    W=(\pi_{XR})_!
           \big(\pi_{YX}^* F\cdot\pi_{YR}^*[\mathcal U]\big)
                        \in K_0(X\times R),
$$
三份投影的源都是 $Y\times X\times R$。因两因子的最低陈特征次数为 $p+1$、二，经 $Y$ 推前后最低次数为 $p+1$，且
$$
         \operatorname{ch}_{p+1}(W)
                =a(\pi_{XR})_* \big(
                  \pi_{YX}^*[\Gamma]\cdot\pi_{YR}^*
                                      \operatorname{ch}_2(\mathcal U)\big).
$$
该项不受 Todd 高项影响。此处只在光滑乘积算，随后把普通形式按 $g$ 拉至尖点曲线。由 Künneth 分量及沿固定 $Y$ 的积分，所需读数为
$$
   -a\,\Gamma_*u \pmod {A^p_{\mathbb C}(X)} ,
$$
因参数的两种次数都保持为一时，$Y$ 方向只用 (2) 中的那一项。高次的普通陈特征可能有其它读数。

令 $n=\dim X$。用整数 $b_i$，$1\le i\le n+2$，使
$$
            \sum_i b_i i^j=c\,{\bf1}_{j=p+1}
                      \qquad (0\le j\le n+1),\qquad c\ne0 ,
$$
由 Vandermonde 矩阵清分母。对 $W$ 取 $\sum_i b_i\psi^i(W)$。于是沿 $g$ 的全部正次数读数只剩第 $p$ 个，且模代数类为 $-ac\,\Gamma_*u$。

将 $g$ 预合成尖点曲线的自同构 $s\mapsto -s/(ac)$。主册 1371 式 (1) 的第一项不变，第二项乘 $-1/(ac)$。故现在只有第 $p$ 个读数，恰为 $\Gamma_*u$ 加上一份代数方向。对这份差，或对任意余维表中的复代数方向，使用主册 1372 的平面辅助参数和线丛 $h_c^*\mathcal O(1)$ 逐项校正。整个过程只用了整虚类。非零复数倍通过尖点坐标变换给出，并没有拿一个复数去乘整 $K_0$ 类。

这样得到一份光滑射影参数上的整类和一条尖点有理曲线，准确实现只在余维 $p$ 非零且该项为 $\Gamma_*u$ 的表。按主册 1370 第三节，只要拉至这张固定的有代数数模型的 $C_*$，读数就在 $V_X^p$，不要求 $R$ 有代数数模型。这也完成 [182](./182-higgs-surface.md) 的反向包含。结合该页，得
$$
 B^{p,p}(X)\cap V_X^p
        =B^{p,p}(X)\cap\ker\theta_X^p
        =\sum_i(\Gamma_i)_* V_{Y_i}^1 .
$$

## 三　整批取等与代价

式 (1) 的下界由主册 1371 直接给出。上界取 $\bar v_{bi}$ 的张成 $E$，在 $E$ 选线性截面 $j:E\to V$。完全按主册 1372 第一节，将对称代数分别映到各批的 $D_b^\#$，除以共同核取原点的有限子概形，随后在 $\mathbf P(\mathbb C\oplus E)$ 上将它压为一点。用主册 1370 构造同一份整类，所得读数是 $j(\bar v_{bi})$，半正规化的特殊纤维已有逐阶维数 $\dim P_j$。

每份余差 $v_{bi}-j(\bar v_{bi})\in V\cap B$，依前两节用有限个光滑射影因子取得。对每批每个位置分别添这些因子。其本批映射只沿对应坐标 $t_i$ 使用 $\mathbb A^1\subset\mathbf P^1\to C_*$ 再连到相应参数，其他批恒为尖点的像。因而这个因子在整份 $D_b$ 上仍为常值，且只校正一条指定轴。对所有因子上的整类取拉回再相加，得到所需的单份整类。

原先压点的正规化同全部新因子一起取积，仍是有限、各点剩余域不变的同胚，且源光滑，故给出新参数的半正规化。特殊纤维作为概形仍是同一份，(1) 及各阶等号全都保持。若 $E=0$，原压点空间取一点即可，所以此时可使参数光滑。反之光滑参数的半正规化纤维长度为一，下界排除了 $E\ne0$。

对贝蒂有理霍奇输入，$B$ 与 $A$ 在其复张成中截出同一子空间，故回到主册 1372。对一般复输入，两种代价确可不同。例如两张不同源且有代数数模型的椭圆曲线之积 $X$，$V_X^1=H^{1,1}(X)$，对角对应给 $B^{1,1}=H^{1,1}(X)$，而 $A^1_{\mathbb C}$ 仅二维。取一条轴及任一 $A$ 外输入。有理支配的最低长度为二，允许任意射影参数后长度为一。这验证了参数类的区别；没有从有理霍奇型单独推出它属于 $B$。
