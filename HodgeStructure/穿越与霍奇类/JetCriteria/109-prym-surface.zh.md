# 在一条底曲线上换成属二曲面，同时保住真对应及交型倍率

沿用[第 108 份](./108-simple-pencil.zh.md)。$\widetilde C\to C$ 为一般纤维上属五到属三的连通平展双覆盖。令 $P$ 为 Prym，采用其规范主极化。平展双覆盖的经典 Prym 定理给出，$J\widetilde C$ 上的主极化限制到 $P$ 为该主极化的两倍，可参考 [Mumford 的 Prym 理论及其背景](https://perso.imj-prg.fr/wp-content/uploads/debarre-pub/Periods-MSRInotes2.pdf#page=3)。

## 一　一般 Prym 确为曲线 Jacobian

若主极化的 $P$ 分解为两条椭圆曲线的积，则任一因子 $E$ 在 $J\widetilde C$ 上的限制极化为二。取对偶映射并限制到 $\widetilde C$，得二次映射 $\widetilde C\to E$。次数由推前与拉回复合为乘二读出。相应对合 $r$ 在 $H^1(\widetilde C)$ 上恰在这个因子为正，其余正交补为负。因而 $r$ 与 $\tau$ 在一次上同调上交换，由属大于一时自同构作用的忠实性在曲线上也交换。$r$ 降到 $C$ 的对合在全部 $H^1(C)$ 取负，故 $C$ 超椭圆。这与第 108 份的一般成员矛盾。

不可分解的主极化阿贝尔曲面即属二曲线 Jacobian，在底函数域上同样成立。可在有限扩张后取主极化的光滑 theta 曲线，按 Torelli 下降。属二时 $-1$ 已由超椭圆对合实现，每个主极化 Jacobian 的同构来自唯一曲线同构，下降相容性随之成立。故得一份光滑射影相对极小曲面
$$
   \pi: Z\longrightarrow\mathbf P^1_z
$$
的一般属二纤维 $G$，满足 $JG=P$。文献中的显式属三 Prym 方法可对照 [Bruin，The arithmetic of Prym varieties in genus 3](https://arxiv.org/abs/math/0408069)，这里只用上述几何、极化及下降。

## 二　同一份有理代数对应在变差上缩放二倍

取 $P\hookrightarrow J\widetilde C$ 的极化对偶同态 $\varphi:J\widetilde C\to P$。上面的极化公式给 $\varphi\varphi^\dagger=[2]$。所以
$$
      \varphi^*:H^1(G)\longrightarrow H^1(\widetilde C)^-
$$
为满秩，交替配对缩放二倍。此映射来自一般纤维乘积上的有理除子对应。可先在有限扩张后选两条曲线上的标记点实现 Poincaré 除子，再取迹并除以次数。原同态定义在底函数域上，故各共轭给同一一次映射。取闭包得到 $Z\times Y$ 中余维二的有理循环。适当缩小共同光滑开部 $U\subsetneq\mathbf P^1$ 后，它在该开部上给出一次有理变差的同构到反号部分。

## 三　总空间中的超越部分

为明示交型，取任一曲面纤维化 $X\to\mathbf P^1$ 如上。写 $X_U$ 为限制，$B_X$ 为删去的纤维全部不可约分量在 $H^2(X)$ 中的张成。由恰序列和庞加莱对偶
$$
 B_X^\perp/(B_X^\perp\cap B_X)
 \simeq \operatorname{im}\big(H_c^2(X_U)\to H^2(X_U)\big)
 \simeq \operatorname{im}\big(H_c^1(U,R^1)\to H^1(U,R^1)\big).
$$
第一步中 $H_c^2(X_U)$ 在紧化上的像是 $B_X^\perp$，因为曲线并的二次由各分量次数检测。普通限制的核是 $B_X$。第二步按 Leray，开底非紧，紧支撑的底零次和普通底二次为零，剩余的紧支撑底二次在普通端消失。用紧支撑一侧与普通一侧的杯积，交型恰为底与纤维交替配对的组合，含两侧相同的 Koszul 符号。

以上识别都与开底上的相对除子对应相容。对超越类，闭包对应的像在目标上仍超越，因其转置将除子送到除子。超越部分不遇上述代数核。反向对应经极化后除以二便回到原像，余下的差被限制的核杀掉，因此在超越部分实际为零。故
$$
   T(Z)_\mathbb Q\ \simeq\ T_Y,\qquad
   Q_Y(\varphi^*x,\varphi^*y)=2Q_Z(x,y).
$$
此处 $T_Y$ 是 $Y$ 的换层反号中与有理除子正交的方向。特别是 $p_g(Z)=1$。同理 $q(Z)=0$，因为一次全局不变来自一次变差，且 $H^1(Y)^-=0$。可用不变圈定理读出这一点，也可用同一对相对除子对应在一次上直接复合。底为射影直线，纤维光滑开部的全部不变一次类均由总面提供，底上没有额外的一次类。
