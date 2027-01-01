# 分支配对（四）明确的两条根线和点层比较

承 [第三份](./branch-III.zh.md)。写
\[
 \gamma=b/(\lambda^2d),\qquad
 D_\eta=\overline{\{(y_i)\in Y^r:u_i\in\mathbf C^\times,\ \prod_i u_i=\eta\}}.
\]
则 $L$ 中在 $D_\gamma$ 和 $D_{-\gamma}$ 有支撑的子空间各为一条有理线，二者直和为 $L$。两条线的任意配对，包括不同根之间的配对，在 $Y^r\times Y^r$ 上均代数。

## 一、点层落点

以 $p:Y\to\mathbf P^1_u$ 的相对余项 $\mathcal A=j_*\mathcal L[1]$，直和嵌入 $Rp_*\mathbf Q_Y[2]$。沿 $z=u^2$ 作有限推前，在 $\mathbf C^\times_z$ 得两份反常层 $\mathcal P_\pm$，后二次扭曲前者。两端谱依次为 $\Phi_3,\Phi_6$ 的根。任一秩一扭曲之后，因光滑部单值仍含 $\mathrm{SL}_2$，没有全局不变量和余不变量。故普通与紧支上同调均集中在零次且为 $r$ 维。紧支到普通的比较，除各自那一组本原单位根外皆通过。由母册 361、1525 的比较及最高跳数公式，乘积 $\mu$ 上
\[
 K_{\pm,!}=(R\mu_!\mathcal P_\pm^{\boxtimes r})^{\mathrm{sgn}}
 \ \longrightarrow\
 K_{\pm,*}=(R\mu_*\mathcal P_\pm^{\boxtimes r})^{\mathrm{sgn}}
\]
是反常层箭头，像为同一点 $\delta_{\gamma^2}$，核的全部单因子为移位一的局部系统。确实
\[
 t=\lambda z\,U(z)^2/V(z)^2,\quad
 U=\sum_i\binom N{2i+1}z^i,\qquad V=\sum_i\binom N{2i}z^i .
\]
$U,V$ 的全部根之积为一，均按跳数二。对 $P$ 的每根 $\tau$，$\lambda z U^2-\tau V^2$ 的根积为 $\tau/\lambda$，跳数一。四者合积即 $b^2/(\lambda^4d^2)$。

## 二、各根的支撑

所有讨论先在 $\mathcal A^{\boxtimes r}$ 的直和项上进行，最后再映入 $Y^r$。令 $B=(\mathbf P^1_u)^r$，
$G=(\mathbf C^\times_u)^r$，$\mathcal F=\mathcal A^{\boxtimes r}$。
在单槽两端不存在特征一，延拓既是 $!$ 又是 $R*$，外积后
$\mathcal F=j_{G,!}\mathcal F|_G=Rj_{G,*}\mathcal F|_G$。
记 $\Gamma_\eta\subset B$ 为根纤维闭包。由于 $p^r$ 平坦且开，$D_\eta$ 正是 $\Gamma_\eta$ 的完整逆像。对任一开部 $O\subset B$，有
\[
 R\Gamma(O,\mathcal F)=R\Gamma(O\cap G,\mathcal F).
\]
因而带闭支撑群也可先去掉全部端点。反向对闭集的普通限制则由 $!$ 延拓和闭集适当性，等于开部上相应的紧支上同调。

在这些群上再投到 $K$ 不变与交替。于是

1. 两根之并支撑整份 $L$。确实推到 $z$ 位置逐槽分符号，平凡扭曲通过比较，故两个最高次由各自点层给出，去掉该点原像即消失。上式保证边界不新增读数。对带支撑群而言两根开部不交，故各根的像相加已满。
2. 两个开根纤维紧支零次的投影维数之和至多二。有限推到 $z$ 后这正是 $H^0((K_{+,!})_{\gamma^2})\oplus H^0((K_{-,!})_{\gamma^2})$。每份至多一维，因为移位一的局部系统在普通茎零次为零。两根被单槽 $H$ 交换，且在 $K$ 不变部上单槽作用与交替交换，故各至多一维。
3. $\mathcal F$ 由单槽辛配对给出 Verdier 自对偶（略 Tate 移位），与 $K$ 及交替相容，故每根的带支撑零次投影也是至多一维。合并前两点得各根的像恰为一维且独立。

按相对直和项的包含与收回，某个 $L$ 内的类在 $D_\eta$ 外限制为零，当且仅当其在 $\mathcal F$ 的相应位置上限制为零。这里用的是底开部的适当换底，无须把 $D_\eta$ 看成光滑簇。于是确实是 $Y^r$ 中的两条有理支撑线。每一条在 $L_+,L_-$ 上的投影都非零，否则单槽 $H$ 不会将它送到另一条。

## 三、无条件的分离

任选两根（可相同）上的有理生成元 $\delta_\eta,\delta_{\eta'}$。第三份给
$\delta_\eta\boxtimes\delta_{\eta'}$ 的代数代表；带支撑外乘给这个类在 $D_\eta\times D_{\eta'}$ 里的上同调支撑。两个结论先各自成立。要让代表本身就在这个积中，仍要新几何输入。下一份在带反演的参数族给出这样的代表，连两枚生成元也分别有代数循环。
