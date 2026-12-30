# 122　所有方向上真实小谱与同一张一次图的相对误差

承[119](./119-balance.md)–[121](./121-components.md)的假设。特别是 $E_a=\bigoplus_{i=1}^s F_i$ 的稳定分量两两不同构。度量固定，用实际切片 Chern 联络定义
$$
          \Delta_z=\bar\partial_{\mathcal E nd(E_{a+z})}^*
                             \bar\partial_{\mathcal E nd(E_{a+z})}
$$
作用在 X 上的端态零形式。它的特征值按非降序计重数，记为 $\lambda_j(z)$，从 $j=1$ 开始。

给顶点 i 质量 $m_i=\operatorname{rk}F_i\cdot\operatorname{Vol}(X)$。在 $\mathbb C^s$ 用以下质量范数和能量定义图 Laplace 算子的广义特征值 $\mu_1(z)\le\cdots\le\mu_s(z)$，
$$
     |c|_m^2=\sum_i m_i|c_i|^2,\qquad
     Q_z(c)=\sum_{i\ne j}\|D_{ij}(z)\|_{L^2}^2 |c_i-c_j|^2 .
$$
此处 z 按实位移记，一次映射代入 $z^{1,0}=(z-\mathrm i Iz)/2$。有向边逐条计入，不在外面再乘二。

**定理。** 存在与 z 的方向无关的常数 $C,\delta>0$，使充分靠近零时
$$
       (1-C|z|)\mu_j(z)
          \ \le\ \lambda_j(z)\ \le\
       (1+C|z|)\mu_j(z)\quad(1\le j\le s),
        \qquad \lambda_{s+1}(z)\ge \delta .
$$

这给的是相对误差。即使在趋于零时，位移到某个跳跃子空间的距离比 $|z|$ 的任意固定幂还小，比较常数仍然相同。若某个图特征值已经为零，相应真实特征值也严格为零。

## 一　选择能同时保留全部切开的标架

在每个 X 点，沿 A 的平直线段从 a 到 $a+z$ 作酉平行移动，把所有切片拉回同一光滑 Hermite 丛。搬回的 Dolbeault 算子记为 $D_z$，作用在端态节上。其主部固定，$D_z-D_0$ 为一致 $O(|z|)$ 的零阶算子。设 $P_i$ 是 $F_i$ 上的正交投影，令
$$
      \mathcal H=\ker D_0=\{\textstyle\sum_i c_iP_i\},\qquad
      M_z u=\left.\frac{d}{dt}\right|_{t=0}D_{tz}u\quad(u\in\mathcal H).
$$
$\mathcal H$ 的 $L^2$ 范数即质量范数。由于参数方向的移动平行，交换两方向的导数给曲率，故
$$
          \big(M_z\sum_i c_iP_i\big)_{ij}=(c_i-c_j)D_{ij}(z).
$$
此处下标 ij 表示源 i、靶 j，右端取调和代表。确实 $z^{0,1}$ 贡献的是曲率 $(0,2)$ 部，恒零。标量曲率与端态交换也为零。由[119 第一节](./119-balance.md)知 $M_z u$ 调和，特别与 $D_0$ 的整个像正交，且
$$
                      \|M_z u\|^2=Q_z(c).
$$

## 二　切开上的零使误差降为相对量

在 $\mathcal H$ 上记 $R_z=D_z-M_z$，故 $R_0=0,\ dR_0=0$。对 $J\subseteq[s]$ 记 $P_J=\sum_{i\in J}P_i$。由[120 第四节](./120-affine.md)，在 $z\in K_J$ 时沿整条线段有平行的分解，故在第一节的标架里**固定的** $P_J$ 本身满足 $D_zP_J=0$。另一方面 $M_zP_J=0$ 当且仅当 $z\in K_J$。所以 $R_zP_J$ 在同一线性核上恒零。

从 z 在 $K_J$ 上的正交投影沿直线积分到 z。被积段内参数范数不超过 $|z|$，故光滑性给出
$$
            \|R_zP_J\|\le C_0|z|\operatorname{dist}(z,K_J)
                         \le C_1|z|\|M_zP_J\|.
$$
最后一步是线性映射在核的正交补上有下界。整张核时两端都零。切开总数有限，可取同一常数。

实数 $c_i$ 由小到大排列后，$\sum_i c_iP_i$ 为单位的实倍数再加若干嵌套切开的非负组合。系数恰为相邻两数的差。对其中每一项 $\alpha P_J$，若 i、j 被它分开，则 $\alpha\le |c_i-c_j|$，从而
$$
                          \|\alpha M_z P_J\|\le\|M_z u\|.
$$
对复数分别取实部与虚部，同一估计仍然成立。单位项的余量是零，其余至多 $2(s-1)$ 项。用三角不等式得到
$$
                      \|R_z u\|\le C_2 |z|\,\|M_z u\|,
                         \qquad u\in\mathcal H .
$$

这里用到每个切开在原平坦坐标下的精确性。只知 $R_z=O(|z|^2)$，则沿逼近某个切开的方向无法得到这个估计。

## 三　与其余全部端态正交比较

任取 $u+v$，其中 $u\in\mathcal H$、$v\perp\mathcal H$，先在光滑节上计算。紧曲面上椭圆谱隙给 $\|v\|\le C_3\|D_0v\|$。于是
$$
  \|D_z(u+v)-(M_z u+D_0v)\|
        \le C_4 |z|\left(\|M_z u\|^2+\|D_0v\|^2\right)^{1/2}.
$$
第一节已证括号里的两项正交。用三角不等式及反向三角不等式，真实二次型 $\|D_z(u+v)\|^2$ 夹在
$$
                       (1\pm C_5 |z|)\big(Q_z(c)+\|D_0v\|^2\big)
$$
之间。两边的型域都是一次 Sobolev 空间，可由光滑逼近。右边直和模型的头 s 个值恰为全部图特征值，因为它们一致 $O(|z|^2)$，其后从固定正谱隙开始。由极小极大原理得到结论。

[下一份](./123-orders.md)从同一个估计读出不同阶数的强制分裂及每一层的首项系数。
