# 一条实圈（三十一）固定开根的平方类。先把两条周期分开

沿主册 W1593、W1636、W1640。令 $Y$ 是光滑连通单连通复射影簇，$N=\dim_{\mathbf C}Y=2r-1\ge5$，实流形 $M=Y(\mathbf C)$ 为 $Z=Y\times\bar Y$ 的实对角。固定 $E:y^2=x^3+x$，$C=E(\mathbf R)$。为与低次乘积的商区别，投影仍记 $\pi$，下文的 $P$ 表示函数。以下均为手证。

在 $\mathbf C(Z)$ 中固定一枚有理函数 $P$，在 $M$ 邻域正则且没有零。令 $U$ 是 $Z$ 删去 $\operatorname{div}(P)$ 奇阶分量后的开部，取平展二盖及实参数截面
\[
      V\xrightarrow{q}U,\qquad h_P^2=P,\qquad
                \sigma:M\longrightarrow V,\qquad q\sigma=\operatorname{id}_M .
\]
一如 W1640，$h_P$ 只须在 $M$ 的邻域是正则单位，盖沿偶阶位置用正规化延拓。$M$ 单连通，截面存在且两份相差换支 $\tau$。允许整盖分裂。以下可任意缩小 $U$ 但不删实点，各结论不变，因为小开部的循环在 $V\times E$ 可取闭包，再作反号和椭圆一次投影。

令 $\mathcal A_P$ 是 $V\times E$ 上余维 $r$ 有理代数循环在 $(\sigma,1)$ 上的全部反号混合读数，即先取 $(1-\tau^*)/2$，再取椭圆端一次的代数投影，最后沿 $(\sigma,1)$ 拉回。因此
\[
   \mathcal A_P\subset H^N(M,\mathbf Q)\otimes H^1(E,\mathbf Q),\qquad
              B_P=\int_C\mathcal A_P\subset H^N(M,\mathbf Q).
\]
两空间均与截面的二选一无关。对 $s_E=y/x$，取主册 W1636 的抛物弧 $I$ 和薄开拓扑盘 $O\supset I$，以及其上满足 $h(2)=\sqrt2$ 的平方根 $h$。记
\[
                     L=s_E^{-1}(h(I)),\qquad \eta=[L]^\vee .
\]
沿 [J493](../JetCriteria/493-quartic-arc.zh.md)、[J506](../JetCriteria/506-fermat-one.zh.md)，$L$ 为嵌入拓扑圈，$\int_C\eta=\pm1$。取 $O$ 足够薄使 $s_E^{-1}(h(O))$ 落在 $L$ 的小环邻域。

**固定平方类定理。** 任意 $0\ne w\in H^N(M,\mathbf Q)$，下列条件等价。

1. $w\boxtimes\eta\in\mathcal A_P$。
2. 对这份 $O$，存在实正则复值函数 $d$ 和任意有限阶实正则复矩阵 $X$，使
   \[
       f=P d^2,\quad f(M)\subset O,\quad X+X^{-1}=f I,\qquad
                       \chi_N(X)\in\mathbf Q^\times w .
   \]
3. 对任意预给薄度都能作到第二条，$X$ 还可取 $N-1$ 阶，在 $\mathbf C[T]/(T^2-fT+1)$ 上逐点自由。可取 **同一份** 非零有理倍率，不随薄度变化。对同一 $P$ 上的任意给定有限批合格 $w$，也能取同一倍率，各张表的 $d$ 允许不同。

若 $P$ 是**实值严格正**的函数，则三条均等价于 $w\in B_P$。因此对正实类与指定非零投影 $u$，把第二、三条末项改为 $\pi\chi_N(X)\in\mathbf Q^\times u$，其充要条件恰为 $u\in\pi(B_P)$。在二根自由的口径最小尺寸正是 $N-1$，由 [J490](../JetCriteria/490-quartic-rank.zh.md)，此最小性用到了 $u\ne0$。

## 一、矩阵给出的另一条周期为什么必为零

设第二条成立。把 $U$ 缩小到所有字母均正则，$P,d,\det X$ 均可逆。在 $V$ 上令 $H=h_P dX$，按 W1640 取椭圆上的相对有限层 $\mathcal T$。$\tau^*\mathcal T$ 与椭圆反演拉回同构，故其 $\operatorname{ch}_r$ 在一次混合项已是反号。

$\sigma^*h_P\cdot d$ 和 $h(f)$ 的比值在连通的 $M$ 上恒为同一个符号，需要时换 $\sigma$。由 W1612 的粘合计算，沿 $C$ 的积分是 $-\chi_N(X)$。另一方面，挑一枚与 $L$ 同调而避开该薄环邻域的平行圈 $L'$。在 $\sigma(M)\times L'$ 上 $\mathcal T$ 的支撑为空，因全部特征点都满足 $s_E=h(f)$。因此沿 $L'$ 的积分为零。这两项积分都只用椭圆端一次，故取混合投影不改它们。$[L']$ 与 $[C]$ 是有理基，前者上的积分为零恰迫使混合类的椭圆位置落在 $\mathbf Q\eta$。这就得到第一条，没有要求二根互异或自由。

## 二、正实类的一条读数给全部周期

假设 $P$ 实值且严格正，取 $\sigma^* h_P=\sqrt P>0$。实结构提升到 $V$ 且逐点固定 $\sigma(M)$。记 $\kappa$ 为 $E$ 上的复共轭。若 $\beta\in\mathcal A_P$，把代数循环取共轭并乘 $(-1)^r$，即知 $(1,\kappa)^*\beta\in\mathcal A_P$。这里共轭遍及 $V\times E$，所以新循环仍是复代数的；所乘符号来自余维 $r$ 的法向。沿 $\sigma$ 拉回后只留椭圆一侧的共轭。两枚反号投影都与共轭交换。

取 $w=\int_C\beta$，令 $\lambda_+$ 为 $\kappa^*$ 不变且沿 $C$ 的积分为一的唯一一次类。因 $\kappa$ 反转椭圆取向且固定实圈，得到
\[
       w\boxtimes\lambda_+
        =\tfrac12\big(\beta+(1,\kappa)^*\beta\big)\in\mathcal A_P.
\]
再作用代数自同构 $J(x,y)=(-x,\mathrm i y)$。其在一次的作用平方为负恒等，故 $\lambda_+,J^*\lambda_+$ 张满有理一次群。事实上
\[
                        \mathcal A_P=B_P\otimes H^1(E,\mathbf Q).
\]
右至左已证。左至右可沿 $C$ 及 $JC$ 取积分，两条都是 $B_P$ 中的元素，且 $[C],[JC]$ 线性无关。故正实情形只检一条周期就够。

由第三条到第二条显然。第一条到第三条的构造见[下一份](./real-ring-XXXII.zh.md)。
