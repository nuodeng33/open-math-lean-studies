# 一条实圈（四十二）用七维实结构的迹给一枚非零的椭圆双周期

续[第四十一份](./real-ring-XLI.zh.md)，记 $H=H^1(E,\mathbf Q)$。$W\to T'$ 是实定义的有限平坦双盖，故可作为一张光滑除子嵌入
\[
                   R=\mathbf P(\mathcal O_{T'}\oplus\mathscr L)
\]
中。具体地，二盖代数的迹零线取为 $\mathscr L^{-1}$，其平方乘法给 $\mathscr L^2$ 的截面，$W$ 在 $\mathscr L$ 总空间上由开平方给出，闭包不遇无穷截面。$R$ 是光滑射影有理四维簇，奇次为零、偶次全代数，因为 $T'$ 是从有理曲面与射影直线的积沿有理曲线依次吹起。

## 一、保留真实交型的有理簇

设 $N=5+2t$，$t\ge0$。当 $t\ge1$ 取分裂实光滑二次超面 $Q^{2t}\subset\mathbf P^{2t+1}$，当 $t=0$ 用一枚实点 $Q\subset\mathbf P^1$。置
\[
       Y=\operatorname{Bl}_{W\times Q}(R\times\mathbf P^{2t+1}).
\]
中心余维二。$Y$ 光滑射影、有理且单连通，偶次全代数。所有奇次来自 $H^3(W)$ 的 Tate 平移，故没有任何椭圆一次的 Tate 平移作为子结构。

$t\ge1$ 时记 $h$ 为 $Q$ 的超平面类，$c=2[\mathbf P^t]-h^t$，其中取实定义的极大平面。按 [J515](../JetCriteria/515-quadric-marker.zh.md)，$ch=0$，$\int_Q c^2=2(-1)^t$。$t=0$ 时置 $c=1$。例外项记为 $e=j_*p^*$，这里 $p$ 投到中心，$j$ 为例外除子嵌入。有实际对应
\[
 \Psi:A\otimes H\longrightarrow H^N(Y),\qquad
           z\longmapsto e\big((b_*a^*z/2)\boxtimes c\big)
\]
省略源上的 $-(t+1)$ 次 Tate 平移。其交型为原来两份交型之积乘
\[
                                \gamma=-\tfrac12\int_Q c^2\ne0 .          \tag{1}
\]
这是因为两份例外项的交数等于中心交数之负。它对实作用满足
\[
             c_Y^*\Psi=\pm\Psi(c_S^*\otimes c_E^*) .
\]
例外 Gysin 使复法方向在共轭下给负号，$c$ 给 $(-1)^t$，其余作用与第四十一份相容。

事实上 $\operatorname{im}\Psi=P(Y)$。$t=0$ 时它是整个中次且无低次奇位置。对 $t\ge1$，另一份中次 $e(H^3(W)\boxtimes h^t)$ 由正次乘积给出。任一总次 $N$ 的两正次乘积中，奇位置必为 $e(x\boxtimes h^j)$，$x\in H^3(W)$，$0\le j<t$。若偶位置来自吹起底，限制到中心的 $Q$ 位置只用 $h$ 的幂。若偶位置是例外项 $e(\beta)$，则 $\deg\beta\le N-7=2t-2$，$Q$ 位置仍只有超平面幂。三份例外项相乘只多一枚中心法丛的一次陈类至符号，$Q$ 位置仍是 $2h$ 的倍数。因此与 $\Psi$ 配对时，$W$ 的三次已经出现两份，其余必须只取 $Q$ 位置，用 $\int_Q c h^t=0$ 即得正交。因 (1) 非退化而另一份全是乘积，上述等号成立。

## 二、真正的顶部循环

以实模型给出的**代数**同构 $\bar Y\simeq Y$ 辨认主册 $Z$ 为 $Y\times Y$。实对角上，第二投影在这种辨认下才是反全纯的 $c_Y$。

取 $S\times S$ 上对角的反号投影，给 $A$ 上交型的逆张量。另取两份 $E\times E$ 上的一次对角。将这三项外乘，在每边的 $S\times E$ 使用 $\Psi$，另两枚 $E$ 保留。得到 $Y^2\times E^2$ 上的实际代数类，余维为
\[
                        2+1+1+2(t+1)=N+1 .
\]

沿 $M$ 积分，再用椭圆交型在两枚曲线位置分别收缩 $x,y\in H$。取 $A$ 上交型的一组对偶基 $u_i,u^i$，则所得双线性式为
\[
 \begin{aligned}
  &\pm\sum_i\int_Y\Psi(u_i\otimes x)\smile c_Y^*\Psi(u^i\otimes y)\\
    &\qquad=\pm\gamma\operatorname{Tr}(c_S^*|A)
                             \int_E x\smile c_E^*y .
 \end{aligned}
\]
整体符号只依赖对角和换序约定。由第四十一份 (1)，前面系数非零。取同一枚非零全纯一次类作为 $x,y$，则 $c_E^*y$ 是非零反全纯一次类，积分不为零。这给非零 $(0,2)$ 投影，因有理性 $(2,0)$ 也非零。

由[第三十六份](./real-ring-XXXVI.zh.md)，同一张连通复二盖已经可以承载全体中次，在任意薄度下实现相应的二根表。另一方面，$P(Y)$ 为十四维，和任何椭圆一次相乘都根本没有目标霍奇类。因而该例区分了**顶部真实代数输入**与**一次混合霍奇输入**，没有给出分裂盖上应有却不能实现的霍奇类。
