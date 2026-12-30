# 曲面核对全陈表的作用

这里在复射影 K3 上工作。$p_S$ 是积分为一的点类，$n(\lambda)=-\lambda^2/2$，$\Gamma_\psi$ 表示用杯积型将二阶上同调等距 $\psi$ 写为两曲面之间的对应。曲面 $S$ 和 $\widehat S$ 可以是同一张，所有二阶坐标经 $\psi$ 对齐。

## 1　核和输入

设 $S\times\widehat S$ 上的普通丛 $\mathcal U$ 给出导出等价，有射影超全纯联络，两曲面上的切片稳定。记 $\operatorname{rk} \mathcal U=q$，$\kappa=1/q$，每秩首类 $b_S+b_{\widehat S}$。要求

$$
 e^{-b_S-b_{\widehat S}}\frac{\operatorname{ch}\mathcal U}{q}
 =(1-p_S)(1-p_{\widehat S})+\kappa^2p_Sp_{\widehat S}
 -\kappa\Gamma_\psi.
$$

见 [53](./53-actual-reflection.md) 的具体构造。若只在沿 $S$ 积分的方向使用，只需 $S$ 切片稳定。给 $S\times A$ 上简单的普通丛 $F$，带射影超全纯联络，行列式度量取调和代表，$A$ 为紧平坦超 Kähler 环面。每秩首类写为 $d+c$，前者在 $S$，后者在 $A$，要求 $c$ 在同步旋转下不变。扭以曲面线丛 $K$，令

$$
 \lambda=d+b_S+c_1(K),\qquad m=n(\lambda).
$$

要求 $\lambda$ 垂直曲面的三正面。写 $F'$ 为 $\mathcal U\otimes F\otimes K$ 沿 $S$ 的一次推前。

## 2　集中在一次的两种充分条件

每个曲面切片 $E=F|_{S\times\{a\}}$ 都有去迹反自对偶曲率，所以多稳定。若积分纤维有零次或二次上同调，由 $\lambda$ 零度、核的切片稳定性和 Serre 对偶，有一个秩 $q$ 的稳定直和项等于核的曲面切片对偶再张 $K^\vee$。其每秩一陈为 $d-\lambda$。

定义去中心的曲面点费用 $\tau$ 为负的每秩去迹二次陈特征积分。它与 $a$ 无关。令 $r_i,d_i,\tau_i$ 为各稳定项的秩、每秩一陈、点费用。则
$$
 r\tau=\sum_i r_i(\tau_i+n(d_i-d)).
$$
因中心化展开即得，$r=\operatorname{rk}F$。每个 $\tau_i$ 由反自对偶能量非负。$d_i-d$ 垂直三正面。上述坏直和项去迹费用为一，因为核的单个切片 Mukai 平方零，故右边至少 $q(1+m)$。取 $q(1+m)>r\tau$ 即同时排除。大长度的条件只涉及上一份实际丛的秩和一个拓扑数。

若 $\lambda=0$，改用 [54 第 3 节](./54-exact-eight.md) 的大秩辅助因子法。以下只要求所有纤维都集中在一次。

## 3　联络与稳定性

因相对积分纤维只在一次，换底给普通向量丛。导出变换是沿 $S$ 的等价再作统一移位，故 $F'$ 简单。同样，一般 $S$ 切片若简单且 Mukai 各向同性，一般 $\widehat S$ 切片亦然。可以逐点沿同一等价计算。

在总被积丛上，唯一可能不对三复结构同步不变的标量曲率，是由 $b_{\widehat S}$ 的调和代表给出的。沿 $\widehat S$ 的每个可缩小开集先张一条酉线，曲率是该曲率的负数。由 Poincaré 引理可取，它对当前复结构给局部全纯线，过渡仅差局部平坦线。总联络于是超全纯。按主册 605 的相对调和投影证明，沿紧 K3 积分，去掉该标量后的输出局部联络仍超全纯。张回局部线，所得就是全局调和投影的联络，因为沿纤维的调和空间只多了同一一维张量。故输出去迹联络超全纯，除 $b_{\widehat S}$ 外的标量部分也超全纯。调和行列式替换不影响这些性质，因调和投影和同步旋转相容。由简单性及 Hermitian–Einstein 对应，$F'$ 稳定。

## 4　外代数上的作用

以 $H^{\mathrm{even}}(A,\mathbb Q)$ 作系数，将曲面 Mukai 向量按 $H^0,H^2,H^4$ 写为
$$
  V=\frac1r e^{-d-c}(1+p_S)\operatorname{ch}F
           = (A_0,M,D)
$$
其中常数项为 $(1,0,1-\tau)$，$A_0$ 的环面二次项为零。用 $\psi$ 识别曲面二次，式中 $(\lambda,M)$ 是杯积型，$\lambda^2=-2m$。令
$$
 \begin{aligned}
   N&=mA_0-(\lambda,M)-D,\qquad s=N_0=m+\tau-1,\\
   R&=\kappa(M+\lambda A_0),\qquad L=-\kappa^2 A_0 .
 \end{aligned}
$$
则得到全部次数的精确等式
$$
 \frac{e^{-b_{\widehat S}-c}}{qr}
     (1+p_{\widehat S})\operatorname{ch}F'
                    =(N,R,L).                                      \tag{1}
$$

验证只需在 $V$ 上先乘 $e^\lambda$，得 $(A_0,M+\lambda A_0,D+(\lambda,M)-mA_0)$。核的去中心陈表乘两侧 $1+p$ 正好得 $1+\kappa^2p_Sp_{\widehat S}-\kappa\Gamma_\psi$。按此积分并计入一次移位负号，立得上式。于是 $r'=qrs$，新中心和归一向量为
$$
 d'=b_{\widehat S}+\kappa\lambda/s,\qquad c'=c+N_2/s,\qquad
 V'=e^{-\kappa\lambda/s-N_2/s}(N,R,L)/s.
$$
下标是环面实上同调次数。特别
$$
 \begin{aligned}
   \tau'&=1+\kappa^2(\tau-1)/s^2,\\
   M'_2&=\frac{\kappa}{s}\left(
          M_2+\frac{\lambda}{s}\big((\lambda,M_2)+D_2\big)\right),\\
   A'_{0,4}&=\frac{m A_{0,4}-(\lambda,M_4)-D_4}s
                           -\frac{\big((\lambda,M_2)+D_2\big)^2}{2s^2}.
 \end{aligned}                                                     \tag{2}
$$
$M_2$ 为主册 637 的去迹二次混合项。$A_{0,4}$ 为纯环面项，$D_2,M_4,D_4$ 分别是高一、二层输入。最后一行明确指出换掉同混合项但高阶不同的内部实现，可能具体改变什么。

若 $\tau=1,D_2=0$，$M'_2$ 就是 $M_2$ 在曲面侧关于 $\lambda^\perp$ 的反射乘 $\kappa/m$。后续使用这种精确反射时，还需证明 $D'_2$ 仍为零。当 $\lambda=0$ 时直接使用 (1)，见 [54](./54-exact-eight.md)。
