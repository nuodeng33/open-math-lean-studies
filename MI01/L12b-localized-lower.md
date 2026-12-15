# L12b：从局部惩罚极值到任意近秩一输入的下界归约

**归约定理。** 固定 $3/2\le p<2$、$0<\kappa\le1/\sqrt2$。任取相容有限复矩形块组成的两行块阵 $T$。记 $C=C_p(T)=(\|T_{ij}\|_p)$，归一化其首奇异值为 $1$，记次奇异值为 $r$、首左非负单位奇异向量为 $h=(u,v)^t$。有仅依赖 $p,\kappa$ 的 $r_*>0$ 使下述命题成立：

若 $u,v\ge\kappa,\ 0\le r\le r_*$ 且 $\|T\|_p<\|C\|_p$，则在相同的两个输出维数上限内，存在另一个**原下界的严格违例**，至多三列，且其**真梯度** $J_p(C')$ 至多一列逐项非负。新表可保持在稍大的谱窗口内，首左向量分量至少 $\kappa/2$，次首奇异值比至多常数倍的 $r$。

这是对任意输入的归约，不只排除整个问题的全局最坏点。证明不调用 Signed 或 Opposite；依赖 [L09b](L09b-spectral-neighborhood.md)、[L12](L12-polar-stability.md)、[L12a](L12a-near-rank-one-contacts.md) 的估计及其列明的先决结果。**若采用** Davis 的 [Opposite，定理及 §§6–7](https://itsdavis.com/solved-conjectures/results/audenaert-norm-compression/opposite/)（$1<p<2$ 时任意有限列数，梯度至多一列两项严格正即可），即推得上述整个窗口内的原下界，完全不限制异常列的方向或质量。该外部比较未在这里重新证明或形式化。本文仅为经典证明，未 Lean，不主张首创，未覆盖 $h$ 逼近坐标轴时的一致半径或一般谱比。

困难是：直接将一个小 $r$ 反例换成全局最坏点，可能离开小 $r$ 区。以下选择标量障碍，使局部极值仍能添加列，且正好保有一个**无绝对误差**的双方向标量抵消。仅得到 $O(r^{2p})$ 的误差也不足以排除任意小的严格违例。

## 1. 预备：横向质量的粗下界

以下常数只依赖 $p,\kappa$。置
$$
 s_0=p/2,\quad \alpha=(2-p)/p,\quad q=p/(p-1),\quad s=q/2,\quad t=1/\alpha,
 \qquad \mu=r^p,\quad \tau=\mu^\alpha,\quad \sigma=r^{p-1}.
$$
有 $s_0^{-1}=1+\alpha,\ \sigma^2=\mu^{1-\alpha},\ \sigma^2\tau=\sigma^q=\mu$。
以下先假设 $h_i\ge\kappa/2$，删去全零列，置 $w=(v,-u)^t$，写
$$
 C_j=c_j=h x_j+w y_j,\qquad x_j>0,\quad
 \sum_j x_j^2=1,\quad \sum_j y_j^2=r^2,\quad \sum_j x_jy_j=0 .
$$
断言存在固定 $0<c<1/2$，对充分小的 $r$，
$$
                         \|T\|_p^p\ge 1+c\mu .\tag{1}
$$
$r=0$ 时由正阵 Schatten $p/2$ 拟范数的反三角不等式先按行、再按块得 $\|T\|_p\ge\|C\|_F$（拼接各行用右 Gram，行内用左 Gram）。设 $r>0$。取 $0<\epsilon\le1$，令
$$
 V_j=h x_j+w z_j,\qquad z_j=\epsilon y_j/\tau,\qquad
 \sigma_V=\epsilon\sigma,\qquad M=(VV^t)^{s-1}=hh^t+\sigma_V^{q-2}ww^t .
$$
$MV_j=h x_j+\epsilon^{q-1}w y_j$ 逐项非负。照 L09b §§2–4 以 $|z_j|\le\eta x_j$ 分出核心 $G$，其余为 $E$；固定 $\eta>0$ 充分小，$m_E^2=\sum_E\|V_j\|_2^2\lesssim\sigma_V^2$。在其中的核心规范下，对 $V$ 的正槽选取原块的单位对偶支撑（原块为零时任取单位形状），每个负槽复制同列正槽的形状，再如该稿作同步右酉变换。记形状为 $W_{ij}$、测试块为 $U_{ij}=V_{ij}W_{ij}$。按符号配对有
$$
               \operatorname{Re\,tr}U^*T\ge \langle V,C\rangle=1+\epsilon\mu .
$$

这里**不用** L09b 的小角条件。具体地，L09b 式 (5) 左侧正是 $\|V\|_q^q-\|U\|_q^q$，式 (6) 仍成立。异常非负列的配方及共同形状的 (7) 给 $C_E(M)\ge0$。L09b 式 (8) 仅取第一个不等式：所有形状及核心锚 $Y$ 均有 $q$ 范数一（锚取自核心单位形状），故 $b_W=q(1-\operatorname{Re\,tr}Y^{q-1}W)\le2q$，整包 Gram 余差 $\mathfrak D_{A'}\lesssim m_E^{q-2}m_E^2$。用该稿 (6) 已固定的 $\theta$ 合并两包，得到
$$
              \|U\|_q^q\le\|V\|_q^q+C_1\sigma_V^q=1+(1+C_1)\epsilon^q\mu.
$$
常数与 $\epsilon$ 无关。由 Young 不等式
$$
 (q-1)\|T\|_p^p\ge q\operatorname{Re\,tr}U^*T-\|U\|_q^q
             \ge q-1+[q\epsilon-(1+C_1)\epsilon^q]\mu .
$$
固定充分小的 $\epsilon>0$ 即得 (1)。

## 2. 齐次标量障碍与可变分极值

取 $b_0=c/8$，外层窗口参数 $\mu_0>0$ 充分小。取 $C^1$ 函数 $g(0)=0$，其导数在 $[0,b_0\mu_0]$ 等于一，随后至 $2b_0\mu_0$ 线性降到 $c/4$，以后保持 $c/4$。于是
$$
 c/4\le g'\le1,\qquad 0\le g(\mu)\le\mu,\qquad g(\mu_0)<c\mu_0 .
$$
设 $f(h)=\sum_{i=1}^2(\kappa-h_i)_+^2$，有 $|D_w f|\le2\sqrt f$。对 $O=CC^t$ 的特征值 $\lambda_1>\lambda_2\ge0$ 定义齐次函数
$$
 \mathcal F(O)=\lambda_1^{s_0}\big[1+g((\lambda_2/\lambda_1)^{s_0})-f(h)\big].
$$
在归一窗口 $\lambda_1=1,\ 0\le\mu=\lambda_2^{s_0}\le\mu_0,\ h_i\ge\kappa/2$ 中，$\mathcal F>0$ 且 $\mathcal F\le\|C\|_p^p$。

若内层 $\mu\le b_0\mu_0,\ h_i\ge\kappa$ 有严格违例，则在外层窗口中取
$$
                  \lambda=\min\|T\|_p^p/\mathcal F(CC^t)<1 ,
$$
固定该违例的两个有限行输出维数上限，允许任意有限列数和列宽。确有极小点，且可取各非零标量列外积 $c_j c_j^t$ 线性无关：固定 $O$，将各竖列 $T_j$ 乘 $\sqrt{\omega_j}$，$\omega_j\ge0,\ \sum\omega_j c_jc_j^t=O$。删去零列后这是紧多面体，而 $\operatorname{tr}(\sum\omega_j T_jT_j^*)^{s_0}$ 凹，故可在顶点取不更大值。顶点的正权外积线性无关，至多三个。每一竖列可由其左 Gram 的平方根代替，使列宽不超过两输出维数之和且保持总 Gram 及各块范数。补零到这些固定大小后，整个归一极小化化为紧集上的连续问题。

由 (1) 和 $g(\mu_0)<c\mu_0$ 排除 $\mu=\mu_0$，由 $\|T\|_p\ge\|C\|_F$ 排除 $\mu=0$；而 $h_i=\kappa/2$ 时 $f\ge\kappa^2/4>\mu_0$ 也不可能。故是窗口内点，由齐次性在局部解除归一化，包括任意附加小列的变分。以下在此极值中重新使用 $T,C,h,\mu$ 等记号，有
$$
       1/(1+\mu)\le\lambda<1,\qquad f(h)\le g(\mu)\le\mu .
$$
外层 $\mu_0$ 的所有充分小要求均与被排除的反例独立；对实际反例还可令 $\mu_0=r_{\rm in}^p/b_0$，给出定理所说的比例控制。

## 3. 真梯度和调整梯度

在有序正交基 $(h,w)$ 中，
$$
 K=s_0^{-1}D_O\mathcal F=
 \begin{pmatrix}l&b\\ b&g'/\tau\end{pmatrix},
 \qquad l=1+g-\mu g'-f=1+O(\mu),\qquad
 b=-\frac{D_w f}{2s_0(1-r^2)}=O(\sqrt\mu).
$$
导数按迹配对；非对角项来自 $\mathrm dh=w(w^t\mathrm dO\,h)/(1-r^2)$。令
$$
 k=\lambda l,\quad \gamma=k^{1+\alpha}=1+O(\mu),\quad
 \zeta=b/l,\quad \tau'=\tau l/g'\asymp\tau,\quad
 L=K/l=\begin{pmatrix}1&\zeta\\\zeta&1/\tau'\end{pmatrix},
 \quad H=L^{-1}=\frac1{1-\zeta^2\tau'}
    \begin{pmatrix}1&-\zeta\tau'\\-\zeta\tau'&\tau'\end{pmatrix}.
$$
故 $L\succ0$，且在**原行基**中 $H$ 逐项严格正，$L$ 非对角严格负。调整梯度列为
$$
 d_j=L c_j=X_j(h+e_jw),\qquad
 X_j=x_j+\zeta y_j>0,\qquad X_j e_j=\zeta x_j+y_j/\tau' .
$$
这里 $x_j\ge(\kappa/2)\|c_j\|_2$，且
$$
      \sum X_j^2=1+\zeta^2 r^2,\qquad
      \sum X_j^2 e_j^2=\zeta^2+(r/\tau')^2\lesssim\sigma^2 .
$$
固定一条锚列 $i$，使 $|e_i|\lesssim\sigma$。它的调整梯度和原列均严格正。

置 $Q=TT^*,\ P=Q^{s_0}/k,\ R=P^\alpha$，有
$$
 \mu'=r^2/\tau'=\mu g'/l\asymp\mu,\qquad
             \operatorname{tr}P=(1+g-f)/l=1+\mu' .\tag{2}
$$
在支撑 $\operatorname{ran}Q$ 内追加 $\sqrt\delta F$ 的右导给
$\operatorname{tr}R^\dagger FF^*\ge\gamma\, c(F)^t L c(F)$，因 $R^\dagger=k^\alpha Q^{s_0-1}$ 在支撑上成立。二次配方及块 Hölder 如 [L05](L05-three-ray-lower-bound.md) §1 给，对任意测试竖列 $U$，
$$
 \operatorname{tr}R UU^*\le\gamma^{-1}
      (\|U_1\|_q,\|U_2\|_q)\,H\,(\|U_1\|_q,\|U_2\|_q)^t .\tag{3}
$$
补零后仍可用：压回实际输出支撑的两行尺寸，左侧不变，右侧不增，因原基 $H$ 逐项正。

照 L05 §2 有 $J_p(T)_{aj}=k d_{aj}W_{aj}$，其中 $\|W_{aj}\|_q\le1$、$\operatorname{Re\,tr}W_{aj}^*T_{aj}=\|T_{aj}\|_p$。原块非零取单位支撑（调整梯度为零时也取单位支撑）；原块为零时 $d_{aj}<0$，单侧变分给 $\|J_p(T)_{aj}\|_q\le-k d_{aj}$，可取收缩。令 $A_{aj}=W_{aj}W_{aj}^*$，
$(M_j)_{ab}=\operatorname{Re\,tr}W_{aj}^* R_{ab}W_{bj}$。由 $R J_p(T)=k^{-\alpha} T$ 有 $M_jd_j=\gamma^{-1}H d_j$。由 (3) 纯行测试，$\gamma^{-1}H-M_j$ 两对角非负，且有核 $h+e_jw$，得
$$
       M_j=\gamma^{-1}H-\ell_j(w-e_jh)(w-e_jh)^t,
       \qquad 0\le\ell_j\le H_{ww}/\gamma\lesssim\tau , \tag{4}
$$
其中 $H_{ww}=w^tHw=\tau'H_{hh}$，末步利用 $M_j\succeq0$。

## 4. 替代无惩罚情形的相干值比较

按 L12a 先补零及行酉变换使 $P_{12}\succeq0$。令
$$
 A=h^tPh,\quad B=w^tPw,\quad a=\operatorname{tr}A,\quad m=\operatorname{tr}B,\quad
 a+m=1+\mu' .
$$
$m>0$，否则 $P$、从而 $T$ 的像在 $h\otimes\mathbb C^d$ 内，两行逐块成比例，与 $r>0$ 矛盾。L12 在锚列上给
$$
 0\le G=1-\alpha+\alpha a-h^t M_i h
       =1+\alpha(\mu'-m)-H_{hh}/\gamma+\ell_i e_i^2 .
$$
因 $H_{hh}\ge1,\ \gamma=1+O(\mu),\ \ell_i e_i^2\lesssim\tau\sigma^2=\mu$，得 $m\lesssim\mu$，$a=1+O(\mu)$；不要求 $m\gtrsim\mu$。

关键估计为某常数 $c_2>0$ 下
$$
 G+\sigma^2(m^\alpha-H_{ww}/\gamma)
       +c_2\big[(m-\mu)^2+(\mu'-\mu)^2\big]/\mu
                       <\ell_i e_i^2 .\tag{5}
$$
事实上对 $0\le m\lesssim\mu$，在 $\mu$ 作强凹切线，
$$
 \sigma^2 m^\alpha\le\mu+\alpha(m-\mu)-c_3(m-\mu)^2/\mu .
$$
又 $\sigma^2\tau'=\mu^2/\mu'$，故 (5) 左侧先只保留 $c_3(m-\mu)^2/\mu$ 时至多为
$$
 \ell_i e_i^2+1+(1-\alpha)\mu+\alpha\mu'
                  -\frac{H_{hh}}{\gamma}(1+\mu^2/\mu').
$$
由 $k=\lambda(1+g-f)/(1+\mu')<(1+\mu)/(1+\mu')$、$H_{hh}\ge1$，末项中被减的量严格大于 $\phi(\mu')/(1+\mu)^{1+\alpha}$，其中
$$
 \phi(z)=(1+\mu^2/z)(1+z)^{1+\alpha}.
$$
在 $z=\mu$ 处，$\phi(z)/(1+\mu)^{1+\alpha}$ 的切线恰为 $1+(1-\alpha)\mu+\alpha z$；且在 $\mu,\mu'$ 间
$$
 \phi''(z)=(1+z)^{\alpha-1}
 \left[\alpha(1+\alpha)+\frac{\mu^2}{z^3}
        (2+2(1-\alpha)z+\alpha(\alpha-1)z^2)\right]\gtrsim1/\mu
$$
因 $z\asymp\mu$。这证明 (5)。这里用的是严格违例本身，不要求任何固定的幅度。

## 5. 锚列误差仍相对于接触亏量

用 $H_0=A/a$ 代替 L12a §§2–3 中的归一锚 $H$（本稿 $H$ 已给标量二阶逆阵使用）。写 $Y=H_0^{1/q}$，并定义
$$
 A_*=a^\alpha-\operatorname{tr}H_0^{1-\alpha}h^tRh,\qquad
 B_*=m^\alpha-\operatorname{tr}H_0^{1-\alpha}w^tRw,\qquad
 D_i=\sum_{k'=1,2}\left[b_Y(W_{k'i})+
           \|A_{k'i}^{s/2}-H_0^{1/2}\|_2^2\right].
$$
形状取 L12 保证的共同右酉规范，$b_Y$ 为其式 (1) 所用的 $q$ 次幂一阶余差。L12a (5) 对任意 $a,m>0$ 成立，得 $A_*,B_*\ge0$ 及 $\operatorname{tr}(B-c_0 A)_+\lesssim m^{1-\alpha} B_*\lesssim\sigma^2 B_*$，其中 $c_0=(\kappa/2)^2/2$。照 L12a (6)–(7) 的证明得
$$
 \begin{aligned}
 D_i+A_*&\lesssim G+(a-1)^2+\sigma^2 B_* ,\\
 H_{ww}/\gamma-\ell_i=w^t M_i w
    &=m^\alpha-B_*+O\big(D_i+\sqrt{\tau B_*D_i}\big).
 \end{aligned} \tag{6}
$$
首式只需把 $A^{1/2}$ 改为 $H_0^{1/2}$ 的平方误差计入；次式仅需 $m^\alpha\lesssim\tau$，不需反向下界。

将 (6) 代入 (5)，用 $a-1=\mu'-m$，得
$$
 G+c_4(a-1)^2/\mu+\sigma^2 B_*
   <C\sigma^2 \ell_i+C\sigma^2\left(D_i+\sqrt{\tau B_*D_i}\right).
$$
先将末项吸收到 $\frac12\sigma^2 B_*+C'\sigma^2 D_i$，再以 (6) 首式吸收 $\sigma^2 D_i$。因此
$$
       \ell_i>0,\qquad B_*\lesssim\ell_i,\qquad
       D_i+A_*\lesssim\sigma^2\ell_i .\tag{7}
$$
这恢复 L12a (8)。该稿 §3 的证明只需 (7)、$a\asymp1$、$m\lesssim\mu$、$\sigma^2\lesssim\tau$，从而逐行 $d=1,2$ 仍有
$$
 c_d^\circ=a^\alpha h_d^2+m^\alpha w_d^2,\quad K_d=R_{dd}-c_d^\circ A_{di}^{s-1},
 \qquad
 \|K_d\|_t^t\lesssim\sigma^2\ell_i,\quad
 \operatorname{tr}K_d^2 A_{di}^{2-s}\lesssim\tau\ell_i .\tag{8}
$$

## 6. 排除真梯度的第二条非负射线

设 $J_p(C)_j=h x_j+w y_j/\tau$ 逐项非负，则 $e_j^0=y_j/(\tau x_j)\in[-u/v,v/u]$，两原块均非零。调整后的梯度参数为
$$
 e_j=\frac{\zeta+(g'/l)e_j^0}{1+\zeta\tau e_j^0},\qquad
             -u/v-o(1)\le e_j\le v/u+o(1),
$$
因 $0<g'/l\le1+O(\mu)$。两形状均单位，虽不要求调整后的梯度逐项正。

若 $\Delta=e_j-e_i\ne0$，置 $L_*=\ell_i+\ell_j>0,\ b_i'=h+e_iw,\ c_i'=H b_i'$。在 (3) 取正锚 $U_d=(b_i')_d W_{di}$ 取等，按 L12a (10) 追加一输入坐标的右导，得
$$
 \sum_{d=1,2}\lambda_d f_d\le\ell_j\Delta^2,\qquad
 \lambda_d=\gamma^{-1}(b_i')_d(c_i')_d,\quad
 f_d=1-\operatorname{tr}A_{di}^{s-1}A_{dj}\ge0 .\tag{9}
$$
此处只用锚的两个分量严格正，而测试列为 $((b_i')_d W_{dj})_d$；并未对带负号的 $d_j$ 取绝对值。由 $H_{hh}=1+O(\mu\tau),\ H_{hw}=O(\sqrt\mu\,\tau)$ 及 $|e_i|\lesssim\sigma$，有 $\lambda_d=h_d^2+O(\sigma+\tau)$，故 $c_d^\circ/\lambda_d=1+O(\sigma+\tau)$。由 (8)、(9) 及 L12a (11)–(12) 的双谱基换权，因 $|\Delta|\lesssim1$ 得
$$
 (M_i)_{dd}-(M_j)_{dd}=c_d^\circ f_d+
       O\big((\sqrt\tau+\sigma^{2\alpha})L_*|\Delta|\big) .\tag{10}
$$
相加用 (4)，左端为 $\ell_j(1+e_j^2)-\ell_i(1+e_i^2)$；右端由 (9) 至多 $(1+o(1))\ell_j\Delta^2+o(1)L_*|\Delta|$。消掉精确的二次项并用 $e_i=O(\sigma)$，得
$$
                 \ell_j-\ell_i\le o(1)L_*|\Delta|,\qquad \ell_i\ge L_*/3 .
$$
若 $\Delta>0$，取 $d=1$，则
$$
 (v-u e_j)^2-(v-u e_i)^2=-u\Delta[2v-u(e_j+e_i)]\le-c_5|\Delta|
$$
因方括号至少 $v-o(1)$。若 $\Delta<0$，取 $d=2$，同理用 $2u+v(e_j+e_i)\ge u-o(1)$。因此 (4) 给对应行 $(M_i)_{dd}-(M_j)_{dd}\le-c_5 L_*|\Delta|/4$，与 (10) 及 $f_d\ge0$ 矛盾。所有 $o(1)$ 一致于列数、尺寸和可能任意小的射线间隔。

故每一真梯度逐项非负列的调整参数均等于锚参数，$L$ 可逆使其原列均与锚共线。§2 已取线性无关的外积，故这样的列至多一条。极小点因 $\lambda<1$ 且 $\mathcal F\le\|C\|_p^p$ 仍是**原下界**严格违例。归约得证。

**边界。** 本稿仅用调整梯度来建立接触，交给外部 Opposite 的是假想违例本身的真梯度。即使不调用该结果，§6 还给：对任意固定 $0<\eta<1$，极小点中两原块非零且 $-(2-\eta)u/v\le e_j\le(2-\eta)v/u$ 的列也必须与锚共线（两方括号仍有固定正下界）。这不排除任意远的符号列，不能将独立归约本身标成独立的全窗口解。
