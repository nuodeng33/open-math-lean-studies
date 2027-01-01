# 读数的横向极点　由图层的消去理想直接控制

沿主册 W1351，令 $X$ 光滑复射影，$k=\overline{\mathbb Q}$，$Z$ 为任意闭子概形，$I$ 为其理想，$Z_b=V(I^b)$。不要求正则浸入。设 $T=X[t]/t^m$，$m\ge2$，$J$ 是 $T$ 上**完美相干层**，$M$ 是其一枚自同态，满足
$$
                            I^b M=0 .                               \tag{1}
$$
例如 $J$ 本身由 $I^b$ 杀掉即可。对任何 $p$，用沿 $X$ 的 $k$ 微分，定义普通插入迹
$$
 C_{p,k}(J,M)=\operatorname{Tr}(M\operatorname{At}_{X/k}(J)^p)/p! .
$$

**结论。** 每个系数都在以下固定的有限极点像内
$$
 [t^j]C_{p,k}(J,M)\ \in\
     \operatorname{im}\bigg[
      \operatorname{Ext}^p_X(\mathcal O_{Z_b},\Omega^p_{X/k})
             \xrightarrow{\ \mathcal O_X\to\mathcal O_{Z_b}\ }
             H^p(X,\Omega^p_{X/k})\bigg].                           \tag{2}
$$
再投到相对复数底，得到普通读数的界。$M$ 并不需要幂零。若输入为有限个满足同一 (1) 的生成层，再作交错和、直和、按 W1351 有限自由推前并改用关系末核，原算子的所有相应项仍受 (2) 约束。这里指**保留 (1) 的插入项**。若将 $M$ 改成 $1+M$，需 $I^bJ=0$ 或另行扣去恒等项的贡献。

## 一　关键因子分解只有一个

写 $\mathcal E=R\mathcal H\!om_T(J,J)$。因为 $J$ 是处在零次的一份相干层，
$$
 \mathcal H^i(\mathcal E)=0\quad(i<0),\qquad
 \mathcal H^0(\mathcal E)=\mathcal E nd_T(J)
                 \longrightarrow\mathcal E
$$
中最后一箭头是标准截断。由于 $J$ 完美，$\mathcal E=J^\vee\otimes^{\mathbf L}J$。把 $M$ 看成 $\mathcal O_T\to\mathcal E$ 的态射，它就是先取普通自同态层的相应截面再走上述截断。由 (1) 这份态射实际经过
$$
          \mathcal O_T\longrightarrow\mathcal O_{Z_b\times\operatorname{Spec}A_m}
                    \longrightarrow\mathcal E nd_T(J)
                    \longrightarrow\mathcal E .
$$
因此和以下态射复合
$$
 \mathcal E
   \xrightarrow{\ \mathrm{id}\,\otimes\,\operatorname{At}_{X/k}(J)^p/p!\ }
     J^\vee\otimes^{\mathbf L}J\otimes^{\mathbf L}
                        \mathrm{pr}_X^*\Omega^p_{X/k}[p]
   \xrightarrow{\operatorname{ev}}\mathrm{pr}_X^*\Omega^p_{X/k}[p]
$$
时，得到的插入迹也经过该商。由 $T\to X$ 有限平坦及导出伴随，
$$
 \operatorname{Ext}^p_T
    (\mathcal O_{Z_b\times\operatorname{Spec}A_m},\mathrm{pr}_X^*\Omega^p_{X/k})
   \simeq \operatorname{Ext}^p_X(\mathcal O_{Z_b},\Omega^p_{X/k})
                                      \otimes_\mathbb C A_m .
$$
按 $t$ 逐项即得 (2)。底微分层即使不是有限秩，右边只用了有限个拷贝的直和。

上述普通 Atiyah 类可先对完美复形取导出的一次类，再投到普通微分并作外积。它同 W1351 的等变消解取迹一致。事实上在等变丛复形上，取复形按次数的截断过滤，各项算子保持过滤。局部连接可按项直和选择，表示 Atiyah 类的总余圈由项上的连接差和复形微分的交换子组成，后者严格升项。取幂及插入算子的超迹只看对角，恰是各项的交错和。等价地可用完美复形的 Atiyah 类自然性及迹加性。这一步不需要等变分解中每一项的自同态都满足 (1)。

## 二　正则支撑时的次数含义

若 $Z$ 为余维 $c$ 的正则浸入，$\mathcal F=\Omega^p_{X/k}$，则局部上同调只在第 $c$ 份，且
$$
 \operatorname{\mathcal Ext}^{c}_X(\mathcal O_{Z_b},\mathcal F)
        \simeq (0:_{\mathcal H_Z^c(\mathcal F)} I^b).
$$
可先作 $R\mathcal H\!om(\mathcal O_{Z_b},R\underline\Gamma_Z\mathcal F)$ 的截断即得最低次项。局部正则列的各幂及包含
$I^i/I^{i+1}=\operatorname{Sym}^i(I/I^2)$
也表明上方局部 $\mathcal Ext$ 在其它次都为零。于是 (2) 的来源是该层的 $H^{p-c}$。特别 $p=c$ 时只用其全局截面，不用整个无界极点空间。

当 $Z$ 光滑，局部法坐标为 $x_1,\ldots,x_c$，普通相对复底各形式的这一层只需分式
$$
              \frac{v}{x_1^{1+\alpha_1}\cdots x_c^{1+\alpha_c}},
                          \qquad\alpha_i\ge0,\quad |\alpha|<b.
$$
例如在沿 $Z$ 的完成中展开，分母指数全正的负幂部分给局部上同调。一个单项恰在 $|\alpha|<b$ 时被全部 $b$ 次单项式杀掉，亦可用正规分次检验。对光滑与一般正则浸入均有每一增加的分次
$$
         \mathcal F|_Z\otimes\det N_{Z/X}
                        \otimes\operatorname{Sym}^{b-1}N_{Z/X},
$$
由两相邻厚层正合列作 $\mathcal Ext^c$ 即得。

## 三　不可混用的两个条件

额外给出一份满足 $I^bJ=0$ 的支撑图层或一张这样的表，才得到这个横向上界。若只给一份 $P,U$ 在 $X-Z$ 局部满长，没有指定表示其图层类的有界厚度层，不能从这一条件直接把 $b$ 改成一。按 W1351、normal/general/162，完全交补集上满长可由任意允许方向实现。两种消去次数也要区分，$U^a=0$ 是图变量上的幂关系，$I^bJ=0$ 才是原簇上横向的条件。
