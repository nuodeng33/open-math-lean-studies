# 用一张光滑平面二次曲线实现一个域微分单项

设 $a\ge3$ 为奇数，$n=a+1,\ d=a-1$，$m\ge n$。取主册 1307 的分裂二次超曲面 $Q^n$、超平面 $D$、域 $k\subseteq k'\subseteq K$ 及读数 $P_{m,k'}$。以下改进[两弧](./quadric-arcs.md)的来源几何。任意一项
$$
                   [c\,db_1\wedge\cdots\wedge db_d]
$$
都可由一张**光滑平面二次曲线和 $D$ 两个截点中任一指定点的 $m$ 阶局部交**给出。只用一根弧的结构层，不再减第二根。将其改成向量丛见[下一页](./quadric-resolution.md)。

## 一　把最高次系数放进一次参数

在常数域上写
$$
          Q:\quad x_0x_\infty+\sum_{i<d} z_i^2+z_d w=s^2,
                       \qquad D=(s=0).
$$
这是非退化分裂型。只讨论 $c\ne0$，零类可另取平凡丛。先取参数 $A\ne1$，置
$$
 \begin{aligned}
 z_i&=b_i x_0\quad (1\le i<d),\qquad z_d=b_d x_0+s,\\
 (1-b_d)w&=A s+x_\infty+\left(\sum_{i<d} b_i^2\right)x_0 .
 \end{aligned}                                                       \tag{1}
$$
在这张平面上，方程恰为
$$
                   (x_0+s)w=s(s+A x_0).
$$
它光滑，因为换坐标 $u=x_0+s,\ y=w-As$ 后为 $uy=(1-A)s^2$。与 $D$ 的两枚截点分别为 $[x_0:s:w]=[1:0:0],[0:0:1]$。令 $Z_A(m)$ 为在前一点的 $m$ 阶厚截面，后一点全部丢弃。此处 $D$ 与二次曲线横截，在 $x_0=1$ 的图卡上
$$
               w=s+(A-1)\frac{s}{1+s}.
$$
$Z_A(m)$ 是 $mD$ 内的正则浸入，余维 $a$，支撑的局部环为 $K[s]/s^m$。在该处理想由前 $d$ 份关系及 $w-s-(A-1)s/(1+s)$ 构成正则列。

若 $A=1$，在前一点的相同定义给 $w=s$，它来自一条整条射影直线与 $mD$ 的交。该线由 (1) 前 $d$ 份关系及 $w=s,\ x_\infty=-b_d s-(\sum b_i^2)x_0$ 给出。故 $P_{m,k'}([\mathcal O_{Z_1(m)}])=0$。这个辅助零值允许直接对其余参数的一根弧读取。

## 二　实际残数

沿用[两弧第二节](./quadric-arcs.md)，对 $[\mathcal O_{Z_A(m)}]-[\mathcal O_{Z_1(m)}]$ 用支撑 Koszul 陈特征。以 $f_i=z_i-b_i$（$i<d$）、$f_d=z_d-b_d-s$、$u=w-s$ 为局部坐标，最后一项的对数差在逆连接中给
$$
        \pm\epsilon\,
         \left(\bigwedge_{i=1}^d d\log f_i\right)
                     \log\left(1-\frac{(A-1)s}{(1+s)u}\right).          \tag{2}
$$
坐标 $u$ 只在本节使用，和第一节的齐次代换无关。按主册 1307 将 (2) 限到 $nD$，只保留域微分 $d$ 次。得到 $db_1\wedge\cdots\wedge db_d$ 乘以上述对数，再除以 $\prod f_i$，至多差固定非零常数。反射取负不影响最后的值，因为 $H^a(nD,\mathcal O_{nD})$ 全体反号。

这里可以直接用 $nD$ 的对偶层。由 $K_Q=\mathcal O_Q(-n)$，$nD$ 的对偶层平凡。仿射图中取对偶生成元，它用 $Q$ 上体积形式除以 $s^n$ 表示，体积形式是 $dz_1\cdots dz_d\,dw\,ds$ 的非零常数倍。这源于对 $x_\infty$ 的偏导为一。相对 $K$ 而言改用 $f_i,u,s$ 后行列式仍为一。因而局部迹就是取
$$
              f_1^{-1}\cdots f_d^{-1}u^{-1}s^{n-1}
$$
的系数，至多差共同非零常数。等价地，在正则参数 $f_i,u,s$ 中作完全交留数，分母为 $f_i,u,s^n$，高次 $u$ 极点逐项取同样的 Laurent 系数。于是 (2) 中对数的二阶及以上项全部消失，第一项留下 $-(A-1)(-1)^{n-2}$. 整体得到
$$
        P_{m,k'}([\mathcal O_{Z_A(m)}])
                       =[\lambda(A-1)\,db_1\wedge\cdots\wedge db_d]   \tag{3}
$$
其中 $\lambda\in k^\times$ 仅依赖常数域坐标和读数定向。取 $A=1+c/\lambda$ 即可。这一步不需要在 $K$ 内开任何根。
