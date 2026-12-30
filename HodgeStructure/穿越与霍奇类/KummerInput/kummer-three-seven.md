# 三秩核的二点理想表示与一次变换

接 [三秩核](kummer-three-kernel.md)。把该核识别为 Kummer 普遍二点理想变换，再作一次 Fourier 变换。

## 一　通用二点理想

仍以 $s,t\in B$，写 $\mathcal Z\subset B_s\times X$ 为和零长度二子概形的通用族。它由吹起 $\widetilde B$ 经 $(p,\pi)$ 给出。把 $P_{L_B}$ 当作极化 $D_B$ 识别下的 Poincaré 线，$D_B$ 不正定但给出的同态仍是同构。令
$$
       \mathscr T=R^1\!\int_{B_s}
                    \mathcal I_{\mathcal Z}L_B(s)P_{L_B}(s,t).
$$
对任一平坦扭转，$L_B$ 只有一次上同调，维数一，故由二点正合列只在一次，且
$$
 0\longrightarrow\pi_*p^*(L_B(s)P_{L_B}(s,t))
 \longrightarrow\mathscr T
 \longrightarrow L_B^{-1}(t)\longrightarrow0 .
$$
最后一项用 $L_B(s)P_{L_B}(s,t)=L_B(s+t)L_B^{-1}(t)$。此扩张所在一次群由有限推前投影公式即 $H^1(B^2,L_B(s+t))=\mathbb C$。吹起不改结构层的推前。该类非零，因为任一 $z\in X$ 上，
$$
    \operatorname{Hom}_{B_t}(L_B^{-1},\mathscr T_z)
       =\operatorname{Hom}_{B_s}(L_B,\mathcal I_{Z_z}L_B)=0
$$
由 [Mukai 的 Fourier 等价](https://doi.org/10.1017/S002776300001922X) 得到。

把这份扩张沿 $t=\hat f x$ 拉回，再张 $\mathcal O_X(jD_B)L_C^k$，两端与三秩核的式 (2) 相同。两份扩张仍在同一维的一次群中，因为拉回后原来的 $s+t$ 成为 $s+\hat f x$，仍可取作整坐标。两者都非零，故
$$
      \mathcal F=(1,\hat f)^*\mathscr T\otimes\mathcal O_X(jD_B)L_C^k .
$$
这里可将 $\mathcal O_X(jD_B)$ 具体取为 $L_B^2$ 的正下降。特别地，$\mathscr T_z$ 在给定 $B_t$ 上确实随二点子概形而改变，同构可用逆等价恢复 $Z_z$。

## 二　两套点费用 $m=2k^2$

以下用高斯 $C=E_{\mathrm i}^2$ 以便选整数等源。记 $m=2k^2$，在三秩核第三节已选的光滑中心
$$
       w=X_1+\delta X_4,\qquad P_C(w)=q_1+\delta q_4
$$
进行构造。$\delta>0$ 无理且充分小，或取第四节允许的邻近有理参数。由三秩核第四节，所有环面切片斜率稳定且首类零，所以全部平坦扭只留一次。令 $\widehat{\mathcal F}$ 为一次 Fourier 直接像，秩 $3m$，对偶度量见主册 557，超全纯由 [主册 605 第四节的局部指标论证](../605-低秩旁因子在全部切片上仍只留中次.md)。简单性由相对等价，故稳定。

取
$$
        \nu=\operatorname{diag}\big(k(1+\mathrm i),-k(1-\mathrm i)\big)
                  : C\longrightarrow\widehat C .
$$
其复行列式 $-m$，两列等长 $\sqrt m$。如主册 557 记
$\mathscr D(q)=-\int_C q\,c_1(\mathcal P)^2/2$，
并令 $q_i^*=\nu^*\mathscr D(q_i)/m$，$Q=(1,\nu)^*c_1(\mathcal P)/\sqrt m$。设 $U_0=\operatorname{diag}((1+\mathrm i)/\sqrt2,(1-\mathrm i)/\sqrt2)$，则 $\nu=\sqrt m\,\operatorname{diag}(1,-1)U_0$。$U_0$ 保持 $q_1,q_2,q_3,q_4$。所以 $(q_i,q_i^*,Q)$ 正是主册 561 的标架在第二位置施 $U_0$ 后所得。特别 $q_1^*=q_1,\ q_4^*=-q_4$，其余两个负方向允许这份正交换基。这里只在比较实外代数时用 $U_0$，实际变换是整数等源 $\nu$。

对 $G=(1,\nu)^*\widehat{\mathcal F}$，按三秩核 (3) 一次积分得
$$
 c_1(G)/(3m)=d_0-e,\qquad
 e^{-d_0+e}\operatorname{ch}(G)/(3m)
   =1-p_X-mp_C+2mp_Xp_C
       -\sqrt m\sum_{i=1}^6\frac{\epsilon_i}2 X_i q_i^*
       -m e p_C .
$$
例如先保留 $-e$ 而只扣 $d_0$，曲面常值行是 $1-e-2p_X$，环面点行是 $-m(1-p_X)$。这也给 $k=1$ 的六秩表，口径为主册 603 的六枚方向及一个三次方向。
