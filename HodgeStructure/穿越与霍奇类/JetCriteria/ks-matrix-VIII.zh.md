# 非对角方向的整块平方与三条椭圆因子的任意行和零方向

沿用 VII，全篇手证。将 $r=(ij)$ 视为 $A=E^g$ 的换位，记 $u_{ij}=e_i-e_j$，$i$ 与 $j$ 交换则变号。令
\[
 \kappa_{ij}=(\partial_i-\partial_j)\otimes(d\bar z_i-d\bar z_j).
\]

## 一、换位的一次通用箭头

两图 $\Delta,\Gamma_r$ 的交是连通的光滑除子 $x_i=x_j$。用 $y-x$ 的 Koszul 解消，$\mathcal{E}xt^0=0$，$\mathcal{E}xt^1$ 是该除子上的平凡直线，其生成元为 $u_{ij}$。故此截面唯一给全局一次扩张 $q_{ij}:K_1\to K_r[1]$。局部用加法对数坐标时，解消间的提升是外代数上的缩并 $\iota_{u_{ij}}$，因为 $rx-x$ 与 $u_{ij}$ 共线，故和两端微分的分次交换子为零。

在两位置取平展等源
\[
 \pi:(a,b)\longmapsto (a+b,a-b).
\]
其余坐标恒等。$\pi\times\pi$ 反拉时，对角分裂成四张核平移图，换位分裂为 $\tau(a,b)=(a,-b)$ 再复合共同二挠平移 $(d,d)$ 的四张图。从主对角返回主对角只可经过 $\Gamma_\tau$，因为 $d\ne0$ 第一坐标就无交。

拉回的一次项在该分支的四处均为 $\partial_b$。反向右卷积的拉回为 $(\tau\times1)^*$ 的同一箭头。由 VII，其平方正是非零倍 $\partial_b\otimes d\bar b$。对角自扩张反拉再取主对角块为单射，因 VII 的 $(x,y-x)$ 坐标下第一槽为通常平展等源反拉，第二槽为 $d\pi^{-1}$ 识别切向。故原平方是非零倍 $\kappa_{ij}$，此倍数对所有换位相同。下文将所有 $q_{ij}$ 乘同一非零常数归一使其恰等于 $\kappa_{ij}$。

## 二、三个点的乘法及完整方程

令 $t,r$ 为两个不同换位。$rt$ 的不动簇余维二，故 $K_1$ 到 $K_{rt}$ 的二次扩张单射到局部二次扩张。事实上低次层都为零。先 $t$ 再 $r$ 的箭头，第二步在核上由 $(t\times 1)^*q_r$ 给出。用 $y-tx$ 作为中间图的方程，第二步提升仍缩并 $u_r$。由此整个乘积对应局部的 $\iota_{u_r}\iota_{u_t}$ 乘固定非零常数。两换位不交时反序恰好取负号。在 $r=(12),t=(23),v=(13)$，同一目标 $rt=tv=vr$，有 $u_{13}=u_{12}+u_{23}$，故三项的系数依次为 $1,-1,-1$。没有可从低次局部层潜入的附加项。

取共同辅助空间 $V$，$B_{ij}\in\operatorname{End}(V)$，满足
\[
 B_{ji}=-B_{ij},\quad B_{ij}^2=p_{ij}\mathrm{Id},\quad
 [B_{ij},B_{kl}]=0\quad(\text{四点互异}),\qquad
 B_{ij}B_{jk}=B_{jk}B_{ik}+B_{ik}B_{ij}\quad(\text{三点互异}).
\]
这是带中心平方的 Fomin–Kirillov 关系。令
\[
 P=\bigoplus_{\gamma\in\mathfrak S_g}\gamma_*F\otimes V,\qquad
 D_{(ij)\gamma,\gamma}=q_{ij}(\gamma_*F)\otimes B_{ij}.
\]
上述逐块计算给
\[
 D^2=\mathrm{ob}_{\sum_{i<j}p_{ij}\kappa_{ij}}(P).
\]
同一箭头不依赖换位朝向。和 VII 一样可加任意已有复制矩阵，平方不出现交叉项。任意 $g$ 均可取 $B_{ij}=1/(z_i-z_j)$，其中 $z_i$ 两两不同，代入通分验证。于是有非对角系数无一为零的实例。

## 三、三因子的全部方向

当 $g=3$，任意对称行和零的矩阵唯一写成 $\sum p_{ij}\kappa_{ij}$。记 $p=p_{12},q=p_{23},r=p_{13}$。若三者不全相等，重排使 $p\ne q$。取复数 $C$，要求
\[
 p(C+q)^2+q(C+p)^2-C(C+q)(C+p)=r(p-q)^2.
\]
这是首项系数 $-1$ 的三次方程，必有复根。

可同时令 $p\ne0$，取 $a^2=p$，
\[
 x=\begin{pmatrix}a&0\\0&-a\end{pmatrix},\quad
 y=\begin{pmatrix}C/(2a)&1\\q-C^2/(4p)&-C/(2a)\end{pmatrix},\quad
 z=\frac{(C+q)x-(C+p)y}{p-q}.
\]
则 $x^2=pI,y^2=qI,xy+yx=CI$，方程给 $z^2=rI$。直接展开 $yz+zx=CI-yx=xy$ 及 $zy+xz=CI-xy=yx$，连同反号给全部六个排序。若 $p=q=r\ne0$，取同样的 $x$，令 $y=x$，用上述第二矩阵取 $C=q=p$ 得 $z$，则 $xz+zx=pI$ 成立。若全零取零矩阵。故重数二同时处理三条边任意权，含退化情形。

这一步只解二阶矩阵。换位群平均仍会杀掉活动三槽上 $\operatorname{Sym}^2 H^1(E)\otimes\wedge^2\mathbf Q^3$ 的全部类。把 $S$ 上的相容变化和特殊非平均表示加进来，还需要新构造。
