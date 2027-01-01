# 506　保留抛物弧小管及全部号，四次式精确为一

取主册 W1636 的弧及开盘
$$
                I_\tau=\{2t-\mathrm i\tau(1-t^2):-1\le t\le1\}
                      \subset O_\tau,\qquad 0<\tau\le1 .
$$
其中原弧取 $\tau=1$。对每个固定 $\tau$，$O_\tau$ 可预给任意薄，避开零，选 $h$ 为 $h(2)=\sqrt2$ 的平方根。端点 $h(-2)=-\mathrm i\sqrt2$。可将 $O_\tau$ 缩小，使 $h(O_\tau)$ 避开 $(-\infty,-\sqrt2]$ 和 $\mathrm i[\sqrt2,\infty)$。取 [504](./504-fermat-affine.zh.md) 的环境。

**工作手证。** 对每个 $0\ne u\in\epsilon(B)$，有实正则的复值坐标 $a,b,U_j,V_j,e_j$，$1\le j\le q=r-1$，在 $M$ 上满足
$$
 \begin{aligned}
            a^4+b^4+\sum U_jV_j&=1,\\
          d=a^2+\mathrm i b^2+\sum U_je_j&\ne0,\qquad
                     s=\sqrt2/d\in h(O_\tau),\\
          f=2/d^2,\qquad z&=-4kab/d,\qquad k^2=-\mathrm i .
 \end{aligned}                                                            \tag{1}
$$
$U$ 横截零，$(U,z)$ 处处非零。令 $f^2-4-z^2=\sum U_j B_j$，按下文取实际正则解。则 [483](./483-quartic-scalar.zh.md) 的 Clifford 表及 [492](./492-quartic-minimum.zh.md) 的 $N-1$ 阶表都给出
$$
              X+X^{-1}=f I,\quad H=sX,\quad
                        \pi\chi_N(X)\in\mathbf Q^\times u.                 \tag{2}
$$
乘子可独立于正的 $\tau$ 和管宽。可同时让 $\tau\to0$，并经实正则共轭后使 $X,X^{-1}$ 的范数同时一致趋于一。反向满足 (1)、(2) 即给实际来源。

## 一　先改标记曲线

令 $L\subset E$ 是 $(y/x)^{-1}(h(I_\tau))$。如 [493](./493-quartic-arc.zh.md)，这是两端缝成的一条简单圈，在两处端点分别与 $C,JC$ 横截一次，避开两条负弧和 $y=0$ 及无穷。两端处出发切线与对应外射线不重合，在弧内部 $f$ 的虚部严格负即可核对。$L$ 的整同调类按一致方向选取时与 $\tau>0$ 无关。

取 [504](./504-fermat-affine.zh.md) 的 $p:F\to E$，在 $L$ 上平展。用 [493 第一节](./493-quartic-arc.zh.md) 使给定的实际读数在 $M\times E$ 上来自纯类 $w\boxtimes[L]^\vee$ 的非零倍，其中 $\pi w=u$。再沿 $p$ 拉回。于是有 $Z_0\times F$ 上真正的代数类，在 $M\times F$ 上为
$$
                        w\boxtimes p^*[L]^\vee
$$
的非零倍。后一枚曲线类的对偶是 $p^{-1}(L)$ 的全部分支，带各自的覆盖方向，总覆盖次数二。

对该类按 [485](./485-quartic-elliptic.zh.md) 操作，只把曲线换成 $F$。所用的相对高扭、直像、仿射补丛及 [484](./484-quartic-parameters.zh.md) 全都允许任意光滑射影曲线，来自曲线的线丛仍只贡献二次。所得小底 $S^N\times F$ 上的零集同调为 $p^{-1}(L)$ 各圈之和的同一非零有理倍。可预先再乘统一整数，使该倍数为整数。按 [505](./505-fermat-zero.zh.md) 将零集安放成这些圈的重复，方向依符号取正或反。这一环表在 $F^\circ$ 中，可在 $p^{-1}((y/x)^{-1}h(O_\tau))$ 中先略微扰到避开 $p$ 像上的 $x=\pm1$，再作半代数逼近。

于是 [486](./486-quartic-graph.zh.md) 至 [488](./488-quartic-ideal.zh.md) 原样得到一张实际图。曲线的局部坐标按 505 的末段。其投影 $D_{\rm alg}$ 在含 $M$ 的仿射开部内由 $q$ 枚函数 $U_j$ 切出，在实点横截。标记图沿 $D'=M\cap D_{\rm alg}$ 满足前述全部开条件。可缩小仿射开部使标记在 $D_{\rm alg}$ 上处处落入 $F^\circ$。

## 二　沿图提升两个坐标

把该标记的两个费马坐标各作任意仿射提升 $a,b$。则
$$
             1-a^4-b^4\in I(D_{\rm alg})=(U_1,\ldots,U_q),
$$
给出 (1) 的 $V_j$。在图上 $d=a^2+\mathrm i b^2=\sqrt2 x/y$。由此 $d$ 在 $D'$ 中的值都在开拓扑盘 $\sqrt2/h(O_\tau)$ 内。用 [489](./489-quartic-transfer.zh.md) 的连续延拓及理想校正，取 $e_j$ 使 $d$ 在整个 $M$ 上都处在这份盘中。缩小仿射开部后它是单位。

现在 $f^2-4-z^2$ 在 $D_{\rm alg}$ 上为零。除理想等式外也可直接写出系数。记
$$
     D_0=a^2+\mathrm i b^2,\qquad D_1=a^2-\mathrm i b^2,\qquad Q=a^4+b^4.
$$
则可取
$$
                B_j=\frac4{d^4}\Big((1+Q)V_j
                             -(d+D_0)(d^2+D_1^2)e_j\Big).
$$
因为 $1-Q=\sum U_jV_j$，$d-D_0=\sum U_je_j$，且 $D_0^2-4\mathrm i a^2 b^2=D_1^2$，乘回立即成立。$D'$ 上的 $(f+z)/2$ 正是 (504) 的 $x$，避开 $\pm1$，所以 $z\ne0$。

## 三　统一读数

沿 $D'$ 经 $p$ 读到的椭圆标记落在 $E-C_-$。由 [489 第二节](./489-quartic-transfer.zh.md) 的交数计算及 (483) 的 Gysin 公式，所得 $\chi_N$ 是这张曲线零图的 $c_r$ 乘曲线端 $p^*[C]^\vee$ 后积分，至多差统一方向号。两张拉回一次的配对为
$$
                    \int_F p^*[L]^\vee\smile p^*[C]^\vee
                         =2\int_E[L]^\vee\smile[C]^\vee=\pm2 .
$$
所以读数是 $w$ 的固定非零倍。$\tau$ 及管宽只改动环路位置和逼近误差，同一小底类、正扭及整数倍均可固定。随后按 491–492 取小表即可。$s$ 已实正则，不需要再在实参数或复函数域作开方。

当 $\tau\to0$，可取 $O_\tau$ 收向实段 $[-2,2]$。两个 $x$ 根的模一致趋于一，因 $\{x:x+x^{-1}\in[-2,2]\}$ 正是单位圆。按 [494](./494-quartic-width.zh.md) 对 $X,X^{-1},H$ 同时取实正则共轭使范数接近谱半径，得所称逼近。此处没有固定有理式总次数。
