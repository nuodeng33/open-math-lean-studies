# 两张刚性曲面。把不在同一轨道的平方根拉到同一个平展覆盖

接[第 86 份](./86-rigid-powers.zh.md)。两张不同的 II 型曲面 $Y_1,Y_2$ 之间还缺一份代数对应，联系各自的二维反号部分。以下在 [Polizzi–Rito–Roulleau 原文](https://arxiv.org/pdf/1703.10646#page=18) 的格和线丛编号上给出一份构造。先在同一张曲面上找到两份不同的商，下一份证明取不变投影后仍然检出所需的整个部分。

## 一　坐标与等源

记 $\zeta=e^{\pi i/3}$，$\mathcal O=\mathbb Z[\zeta]$，$E=\mathbb C/\mathcal O$，$A_0=E^2$。用 $x,y$ 作标准坐标，$D_0$ 是 $y=0,\ x=0,\ y=x,\ y=\zeta x$ 四条椭圆曲线之和。记 $w_1=(1,0), w_2=(\zeta,1)$。按原文引理 4.10，具体取

$$
 \Lambda_0=\mathcal O^2,\quad
 \Lambda_A=\mathbb Z[2\zeta] w_1\oplus\mathcal O w_2,\quad
 A=\mathbb C^2/\Lambda_A.
$$

格包含给出二重等源 $\pi:A\to A_0$。乘二给出八重等源 $f:A_0\to A$，满足 $\pi f=[2]$。写 $D=\pi^*D_0$。用下列记号

$$
 G=A_0[2]=\Lambda_0/2\Lambda_0=\mathbb F_4^2,\quad
 R=\mathbb F_4 \bar w_2,\quad
 B=\ker f=\mathbb F_2\bar w_1\oplus R .
$$

由格向二阶挠的识别是 $\bar\lambda\mapsto\lambda/2\bmod\Lambda_0$。下文仍用 $\zeta$ 记其模二像。

## 二　两根的选择

取原文式 (35) 的 $L_3,L_9$。由命题 4.15 及定理 4.13 证明中的轨道表，两根分属两张不同 II 型曲面。令

$$
 g=-g_3=\begin{pmatrix}0&1-\zeta\\ \zeta-1&1-\zeta\end{pmatrix}
$$

用标准坐标。它保 $D_0$，保两格，有三阶，且在 $R$ 上按 $-\zeta$ 作用。由原文命题 4.15，$g_3$ 对 $3,9$ 各有二循环，$-I=g_3^3$，故 $g=g_3^4$ 保持两个根各自的同构类。

记 $M_j=f^*L_j$。其平方是 $\mathcal O_{A_0}([2]^*D_0)$。因 $D_0$ 对称，

$$
 M_j=\mathcal O(2D_0)\otimes\eta_j,\qquad
 \eta_j\in\operatorname{Pic}^0(A_0)[2].
$$

将 $\eta_j$ 看作 $G$ 的符号角色。两者均为 $g$ 不变，故在 $R$ 上平凡。确实 $g-1$ 在 $R$ 上为可逆的标量。依原文式 (28)、(35)，若 $\psi_j$ 为 $L_j$ 的 Appell–Humbert 半特征，则

$$
 \eta_j(\bar\lambda)=\psi_j(2\lambda)\quad(\lambda\in\Lambda_0).
$$

这里 $\mathcal O(2D_0)$ 的半特征为一，因为对称线丛 $\mathcal O(D_0)$ 的半特征取值于 $\{\pm1\}$。又 $w_1$ 是原文格基首项，$2(0,1)$ 是末项，所以
$$
 \eta_3(\bar w_1)=\eta_9(\bar w_1)=-1,\qquad
 \eta_3(\overline{(0,1)})=1,\quad \eta_9(\overline{(0,1)})=-1 .
$$
模 $R$ 后 $(0,1)$ 代表 $\zeta w_1$。标量自同构 $m_\zeta$ 保持 $D_0$。由 $\zeta^2=1+\zeta$ 在 $\mathbb F_4$ 中成立，直接得
$$
 m_\zeta^*\eta_9=\eta_3,\qquad m_\zeta^* M_9\simeq M_3 .
$$

## 三　同一个几何空间

令 $Y_1,Y_2$ 分别由 $L_3,L_9$ 构成。把两者的阿尔巴内塞映射沿 $f$ 拉回，得光滑射影曲面 $Z_3,Z_9$。向下覆在 $A_0$ 上的分支是 $[2]^*D_0$，其普通四重点为 $G$ 的全部十六个点。两份光滑模型均先在 $G$ 吹起，再用 $M_j$ 减去各例外线两倍作根。因标量 $m_\zeta$ 保持分支并匹配根，它提升成同构 $Z_3\simeq Z_9$。这里在复数上只需取常数的平方根来匹配截面。

于是存在同一张光滑曲面 $Z=Z_3$ 及两份次数八的有限平展态射

$$
 q_1:Z\to Y_1,\qquad q_2:Z\to Y_2.
$$

两份甲板群在 $A_0$ 上分别投到

$$
 B_1=B,\qquad B_2=\zeta^{-1}B .
$$

交集为 $R$，但尚须确认 $R$ 在 $Z$ 上两种提升没有相差一个符号。即使两份曲面有公共平展覆盖，也不能单凭这一点保证所需投影非零。
