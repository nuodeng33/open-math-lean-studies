# 下一步障碍的带权幂迹只依赖整虚类

沿用[第 57 份](./57-leading-obstruction.zh.md)的 $X,B,m,p$，但本篇不需要 $m(p-1)\le2p-1$。令 $J=\mathcal O_B(-mB)$ 为 $mB\subset(m+1)B$ 的平方零核，$A=\Omega_X^1|_B$。对向量丛 $E$ 定义

* $a_E\in H^1(B,\mathcal E nd(E|_B)\otimes A)$ 为普通 Atiyah 类在 $B$ 上取系数。
* $o_E\in H^2(B,\mathcal E nd(E|_B)\otimes J)$ 为向上延一步的障碍，即局部标架转移矩阵任取提升后三重交上的差。

**手证。** 有自然加法映射
$$
 \mathcal P_m:K_0(mB)\longrightarrow
    H^{2p-1}(B,A(-m(p-1)B)),\qquad
 [E]\longmapsto \operatorname{Tr}(a_E\,o_E^{p-1}).
 \tag{1}
$$
此映射杀掉全部来自 $K_0((m+1)B)$ 的像。对每份横向加厚，
$$
      \mathcal P_m([\mathcal O_{Z_m}])=
                        \pm\Psi_m(Z_m)                          \tag{2}
$$
符号只依赖固定的次数和符号规范，并与具体子簇无关。

## 1　对丛的公式

按全局的有序仿射覆盖及局部框架计算。$A$ 可作系数是因 $\Omega^1_{mB}|_B=A$。令 $T_{ij}$ 把第 $j$ 图的坐标变到第 $i$ 图，$\widetilde T_{ij}$ 为任意对 $(m+1)B$ 的提升。按两端不同框架书写，$a_E$ 用 $dT_{ij}$ 限制系数，$o_E$ 用
$$
             B_{ijk}=\widetilde T_{ij}\widetilde T_{jk}
                                      -\widetilde T_{ik}.
$$
前者由乘法法则为一次余循环，后者由结合律及 $J^2=0$ 为二次余循环，改变提升只差余边界。变换标架时采用同一公式，或直接用主部列及提升障碍的自然性。给定丛短正合列，各标架和各转移提升可同时取块上三角。两个类的余循环也块上三角，对角块为子丛、商丛的相应余循环。任意乘积取迹相加，故给出 (1)。若丛提升到下一层，可取真正的转移，$o_E=0$。因 $p\ge2$，这也杀掉下一层任意整虚类的限制。

## 2　用同一份余循环计算复形

取 $mB$ 上 $\mathcal O_{Z_m}$ 的全局有界局部自由分辨 $F^\bullet$。拉回 $B$ 后为 $\mathcal O_Z$ 的分辨，记对象为 $P$。在每张图取相容的自由标架。局部可使分辨是正则列 Koszul 分辨与有限份可缩自由复形之和。在局部环消去所有可逆矩阵元后，剩下的是极小自由分辨，它与 Koszul 同构，缩小邻域后同一分解成立。在 $Z$ 外只有可缩部分。因而各图可以把微分 $D_i$ 提升到 $(m+1)B$，使 $\widetilde D_i^2=0$，只需任取方程提升。标架转移 $\widetilde T_{ij}$ 用逐项提升，不要求为链映射。记
$$
 \begin{aligned}
 U_i &= dD_i, & V_{ij}&=dT_{ij},\\
 C_{ij}&=\widetilde D_i\widetilde T_{ij}
              -\widetilde T_{ij}\widetilde D_j,
 & B_{ijk}&=\widetilde T_{ij}\widetilde T_{jk}
              -\widetilde T_{ik}.
 \end{aligned}
$$
上排系数限制到 $A$，下排自动带 $J$。令 $d_{\rm int}$ 为内部 Hom 微分，Čech 次数在前，总微分为 $\delta+(-1)^a d_{\rm int}$，$a$ 为 Čech 次数。由 $D_iT_{ij}=T_{ij}D_j$ 和结合律，
$$
 \delta U=d_{\rm int}V,\quad\delta V=0,\quad
 \delta C=d_{\rm int}B,\quad\delta B=0,\qquad
 d_{\rm int}U=d_{\rm int}C=0.
$$
例如 $\delta C$ 等于 $\widetilde D_i B_{ijk}-B_{ijk}\widetilde D_k$。于是 $\mathfrak a=U+V$ 与 $\mathfrak o=B-C$ 是总余循环，次数分别为 1、2。

$\mathfrak a\mathfrak o^{p-1}$ 的超迹正是 (1) 对 $[F^\bullet]$ 的值。因为 $U,C$ 内部次数均为一，$V,B$ 为零，只有 $VB^{p-1}$ 贡献内部次数零。逐项取交错和即为虚类公式。这里不需要主张每一种任意复形的障碍都已由这些余循环给出，只须以上局部可提升的分辨有这份具体计算。

## 3　最高位置只剩下一种乘积

计算 $P$ 到自身的局部到整体 Ext。在局部 Koszul 模型中，
$$
             \mathcal E xt_B^j(P,P)=\bigwedge^j N_{Z/B},
$$
积为外乘，因为各基向量由 Koszul 的相应收缩算子表示。系数为向量丛时逐项张量其在 $Z$ 上的限制。局部 Ext 次数至多 $p$，层上同调次数至多 $p-1$。因此总次数 $2p-1$ 的 Ext 只剩 $(p-1,p)$，对此位置既无高次微分进入也无高次微分出去。实际计算时先取最小 Čech 次数 $p-1$ 的项，再取其内部 Ext 类。

对 $\mathfrak a$，内部一次类由 $dD_i$ 给出，Koszul 模型下对应第 57 份的 $\sigma$，即 $\sum e_i\otimes dh_i$。对 $\mathfrak o$，最低 Čech 次数为一，内部一次类来自 $-C_{ij}$。它恰是第 57 份的 $v_{ij}$，至多统一符号。为核对此点，在交上忽略两份可缩直和项，以两个 Koszul 分辨之间的基变换链映射代替 $T_{ij}$。它们都提升结构层上的恒等，故局部链同伦。提升这个同伦后，对 $\widetilde T_{ij}$ 加上 $\widetilde D_i S+S\widetilde D_j$ 不改变 $C_{ij}$，再改变逐项提升只改变 $C_{ij}$ 一个内部边界。基变换模型中，链映射缺口从负一次到零次的矩阵就是两组方程经变换后的差，取 $J$ 并再模 $I_Z$ 后正是两份局部图在 $f^m$ 项的差。

故乘积的唯一最高位置为
$$
        \pm \sigma\wedge\kappa_m^{\wedge(p-1)}
 \quad\text{于 } H^{p-1}(Z,\det N_{Z/B}\otimes A|_Z\otimes J^{p-1}|_Z).
$$
这里 $J^{p-1}$ 表张量幂，不是在结构层里把平方零理想连乘。

## 4　超迹等于忘支撑的 Gysin

对任意向量丛 $G$，从 $R\mathcal H om_B(P,P\otimes G)$ 到 $R\mathcal H om_B(P,G)$，可用第 43 份的第一槽取迹，先与 $P$ 的乘法复合。再前接单位就得到通常超迹。在层 Ext 的第 $p$ 次，它是
$$
      \det N_{Z/B}\otimes G|_Z
        \longrightarrow\det N_{Z/B}\otimes G|_Z
$$
的恒等，至多统一符号。确实在 Koszul 分辨中，一个顶次内部类可取仅从 $K^{-p}$ 到 $K^0\otimes G$ 的矩阵代表。第二槽放入 $K^{-p}$ 后，第一槽只剩 $K^0$，乘法及取迹恢复同一个系数。与第 51 份同理。

对 $G=A\otimes J^{\otimes(p-1)}$，取上节最高位置，再前接单位即为第 57 份的 Gysin。这证明 (2)。故即使不同加厚的单独障碍不消失，只要其带系数虚类和可提升一层，这些投到 $B$ 的外幂障碍之和仍必为零。相反方向未作断言。
