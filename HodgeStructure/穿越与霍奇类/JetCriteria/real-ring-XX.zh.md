# 一条实圈（二十）指定的提升圈恰有两个三阶位置

对主册 W1626 指定的一支，令
\[
                   x(t)=\mathrm i/2+e^{\mathrm i t},\qquad
                    y(t)^2=x(t)^3+x(t).
\]
在椭圆的平直坐标中用 $\omega=dx/y$ 作长度与角度的基准。取提升后的瞬时切线角 $\varphi(t)$，局部计算即可。因所有极点和分歧均已避开，速度处处非零。由对数微分，
\[
 \begin{aligned}
    \varphi'(t)
       &=1-\tfrac12 \sum_{\alpha=0,\mathrm i,-\mathrm i}
             \operatorname{Re}\frac{e^{\mathrm i t}}{x(t)-\alpha} \\
       &=1-\tfrac12\sum_{\rho=1/2,-1/2,3/2}
                          \frac{1+\rho u}{1+2\rho u+\rho^2}\\
       &=\frac{3(5-5u-24u^2-16u^3)}
                     {(25-16u^2)(13+12u)},\qquad u=\sin t .
 \end{aligned}                                                         \tag{1}
\]
换到另一支只把切向反转，(1) 不变。

分母严格正。分子括号在 $[0,1]$ 严格递减，恰有一根 $u_*\in(0,1)$。负半边令 $u=-v$，$0\le v\le1$，括号为
\[
                         2+(v-1)(4v-3)(4v+1)>0 .
\]
确实 $v\le3/4$ 时末项非负，余下区间其绝对值至多 $5/4$。因而仅有 $\sin t=u_*$ 的两处为切线角的临界点，且两处都是单零。

记 $\kappa$ 是按平直弧长的有号曲率，$\dot\kappa$ 也按弧长求导。带符号弧长取零于所选中心，用此中心处单位切向作实轴，法向坐标二次系数为 $\kappa/2$，在 $\kappa=0$ 时三次系数为 $\dot\kappa/6$。由 (1)，两枚特殊位置均有 $\dot\kappa\ne0$，且都不落在原实圈上，因为它们的 $x$ 坐标虚部严格正。

故 [第十九份](./real-ring-XIX.zh.md) 给出实际取值
\[
       d_\delta(u_0)\sim
         \begin{cases}
                  \displaystyle\frac{2H}{|\kappa|}\,\delta^{-2},
                    & \kappa\ne0,\\[4pt]
                  \displaystyle\frac{12H}{|\dot\kappa|}\,\delta^{-3},
                    & \kappa=0 ,
          \end{cases}
\]
其中 $u_0$ 在此表示任意固定的非零已实现方向，$H$ 是从所选中心出发切开一周后，整条真实提升在该中心法向的振幅。中心始终避开原实圈，$\delta$ 是短弧的**半长**。

上界要求的是可以重选有理矩阵表，参数次数没有固定。这里没有用任意正的非零振幅替代 $H$，因为若只走闭路的一段，尤其在三阶位置，则一般不能得到同一首项系数。
