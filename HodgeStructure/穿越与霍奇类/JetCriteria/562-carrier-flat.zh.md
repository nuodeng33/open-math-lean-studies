# 562　直接比较逐面陈形式与原来的整条链

证明[第 561 页](./561-carrier-table.zh.md)的 (1)。仍写 $\pi$ 为欧氏管投影，$M$ 为环境实维，$d=2n$，置
$$
                 u=M-d,\qquad h=M-2p,\qquad B_\epsilon=\zeta_p(P_\epsilon).
$$
在固定较小管中 $B_\epsilon$ 闭，范数至多 $C\epsilon^{-2p}$，仅支撑于 $\widehat C$ 的 $O(\epsilon)$ 管，每份 $2p$ 方格面的积分是 $a$ 乘原交数。

## 一　同一份方格将两项都送到对偶面上

逐坐标作光滑非减变换 $r_\tau$。每条网格线段上，中间部分送到中点，每个网格点左右合计宽 $2\tau\epsilon$ 的带内从左中点单调过渡到右中点，导数至多 $C/\tau$，$0<\tau<1/4$。整个变换同样记 $r_\tau$，位移 $O(\epsilon)$。测试只在距 $X$ 至多 $\epsilon$ 的紧管，故小 $\epsilon$ 下无外边界问题。

对任一光滑 $h$ 形式 $\varphi$，固定 $\epsilon$ 让 $\tau\to0$，则
$$
       \int B_\epsilon\wedge r_\tau^*\varphi
                  - a\int_{\widehat C} r_\tau^*\varphi \to 0 .           \tag{1}
$$
逐个坐标分量看。设 $\varphi$ 这一项为 $f(y)\,dy_I$，$|I|=h$。只须在这 $h$ 个坐标同时贴近网格点时积分，因为有全部 $h$ 枚导数。在余下坐标的一份 $2p$ 面上先排除边缘窄带。对左项，换这 $h$ 个坐标到相邻中点间的对偶面，其导数正是所需 Jacobian。余下坐标的像固定为面中心。令带宽趋零，得到对偶面上的 $\varphi$ 积分乘原 $2p$ 面上的 $B_\epsilon$ 积分，带坐标顺序的取向。被排除的边缘积分趋零，因固定网格时 $B_\epsilon$ 有界，导数乘积在另 $h$ 方向的积分有界。对右项，面交点均横截、远离边界，且 $I$ 坐标沿每枚交点旁的链片是光滑坐标。故同一换元给对偶面积分乘有向交数，各点之外没有其它贡献。按 $2p$ 面的取向和互补 $I$ 坐标的取向拼成环境取向，恰与左项换序相符。再用第 561 页 (2) 即得 (1)。

## 二　选择平移使同伦的代价有界

用直线同伦 $H_t=(1-t)\operatorname{id}+t r_\tau$，其速度为 $O(\epsilon)$，空间导数的每一阶外幂均由
$$
               C\prod_{i=1}^M (1+r'_{\tau,i}(y_i))
$$
控制。按同伦公式，(1) 中的两份测试若换回 $\varphi$，分别引入的误差至多为
$$
 C\epsilon\,\|d\varphi\|_\infty
 \int_{\operatorname{dist}(y,X)\le C'\epsilon}
            \prod_{i=1}^M(1+r'_{\tau,i}(y_i))\,d\nu(y),                   \tag{2}
$$
其中 $\nu$ 分别用 $|B_\epsilon|\,dy$ 或 $\widehat C$ 的质量测度。确实两份流都闭，只有 $d\varphi$ 与速度的收缩项。

对 $|B_\epsilon|$，(2) 内的积分至多 $C\epsilon^u$。每份网格内该乘积对体积的积分为 $(2\epsilon)^M$。有贡献的网格同时距 $X$ 与 $\widehat C$ 为 $O(\epsilon)$，故距 $S$ 亦为 $O(\epsilon)$。$S$ 可由 $O(\epsilon^{-(d-2p)})$ 枚此尺度的球覆盖，因[半代数参数化定理 1](https://arxiv.org/pdf/2009.02082#page=1)取一次导数有界即可。于是方格数有同一上界。再乘 $\epsilon^{-2p}$ 得所需幂次。

对 $\widehat C$，先在网格平移量上取平均。各方向独立且每枚导数平均一，故积分的平均为 $2^M$ 乘该管内的质量，后者按正常管投影至多 $C\epsilon^u$。取一列 $\tau\to0$，由 Fatou 引理可选一般平移，使某个子列上这一积分也至多 $C\epsilon^u$。这里先用不随网格变的原链选平移，再按第 561 页作表。前段对 $B_\epsilon$ 的估计对所有平移一致。由 (1)、(2) 得
$$
   \left|\int B_\epsilon\wedge\varphi-a\int_{\widehat C}\varphi\right|
                        \le C\epsilon^{u+1}\|d\varphi\|_\infty .          \tag{3}
$$

## 三　回到原维数

取 $\varphi=\pi^*\psi\wedge\Theta_\epsilon$，其中 $\Theta_\epsilon$ 为法丛上缩放到 $\epsilon$ 管内的闭 Thom 形式，纤维积分一，范数 $O(\epsilon^{-u})$。因其闭，
$\|d\varphi\|_\infty\le C\epsilon^{-u}\|d\psi\|_\infty$。右侧链测试恰为原来的 $\int_C\psi$。

在左侧先以法向缩回零截面，把 $B_\epsilon$ 换成 $\pi^*(B_\epsilon|_X)$。这一替换的误差至多 $C\epsilon\|d\psi\|_\infty$。确实直线缩回的全微分有界，速度 $O(\epsilon)$，被积的 $B_\epsilon$ 范数 $O(\epsilon^{-2p})$，其同伦项仅在 $\pi$ 投影离 $S$ 为 $O(\epsilon)$ 的法管上有用，体积至多 $C\epsilon^{2p+u}$。将这些量乘 $d\varphi$ 的界得到所列误差。替换后纤维积分即第 561 页 (1)，得证。

这里的同伦均只在测试支撑附近使用，较大固定管内的原有 $\widehat C$ 局部有限且无边界，$B_\epsilon$ 闭。没有假定奇异半代数载体有双 Lipschitz 的光滑管。
