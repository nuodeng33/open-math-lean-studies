# 偶维阿贝尔簇的双覆盖，行列式的唯一支撑纤维由分支交积给定

令 $A$ 为偶维 $n\ge2$ 的复阿贝尔簇，$L$ 丰沛，$D\in |2L|$ 光滑。记 $f:Y\to A$ 为相应光滑双覆盖，$\tau$ 为换层。取

$$
V=H^n(Y,\mathbb Q)^-,\qquad r=\int_A[D]^n=2^n n!\,h^0(A,L).
$$

则 $\dim V=r$。在 $Y^r$ 上取 $s=\sum f_i$。以下结论对每一条光滑分支成立，无需极一般性。

$$
\bigwedge^rV\ \subset\
\ker\left[H^{nr}(Y^r,\mathbb Q)\to H^{nr}(Y^r-s^{-1}(c),\mathbb Q)\right]
\ \subset\ N^nH^{nr}(Y^r,\mathbb Q),\qquad
c=\operatorname{sum}_A(D^n). \tag{1}
$$

$\operatorname{sum}_A$ 表示以阿贝尔簇原点归一化的零循环点和，按重数相加，经有理等价下降。若 $L$ 对称，$c=0$。换成任何其它底点都不能支撑这条线。

## 1. 所有酉扭曲都集中

在 $U=A-D$ 上反号部分是秩一局部系统，沿 $D$ 的小环作用为负一。故任意从 $A$ 扭来的秩一局部系统与它张量后，仍有 $j_!=Rj_*$。纤维上分歧点反号部分为零，所以 $f_*\mathbb C_Y^-$ 恰是该延拓。由于 $U$ 光滑仿射，系数任意局部系统的普通上同调在 $>n$ 为零，紧支撑上同调由对偶在 $<n$ 为零。两者相同故仅剩中次。Euler 数为 $\chi(U)=-\chi(D)=[D]^n$，末步对 $T_D$ 用法丛正合列及高斯–博内。最后的维数公式用阿贝尔簇 Riemann–Roch 及 Kodaira 消失。于是[第 79 份](./79-determinant-sum.zh.md)适用，$s$ 平坦且每条纤维余维 $n$。

## 2. 确定支撑点

有

$$
(f_*\Omega_Y^i)^-=\Omega_A^i(\log D)\otimes L^{-1}.
$$

局部 $x=z^2$，反号部分由 $z$ 乘底空间形式以及 $dz=(z/2)d\log x$ 的外积项生成，故为此式。在 $K_0(A)$ 取交错和，留数正合列及 $\Omega_A^1$ 平凡给出

$$
F=-[L^{-1}]\iota_*\lambda_{-1}(\Omega_D^1).
$$

其中 $\iota:D\hookrightarrow A$。$\Omega_D^1$ 由不变形式生成，取一般截面，零概形 $Z$ 长度为 $r$，在 $D$ 上的类是 $c_{n-1}(\Omega_D^1)=[D|_D]^{n-1}$。Koszul 分辨给 $\lambda_{-1}(T_D)=[\mathcal O_Z]$，故

$$
\lambda_{-1}(\Omega_D^1)=(-1)^{n-1}[\omega_D][\mathcal O_Z].
$$

零维层经线丛张量在 $K_0$ 中不变，$n$ 为偶数，故 $F=\sum_z\operatorname{length}_z(Z)[\mathbb C_z]$。第 79 份 (1) 给出 $\mathcal P_c=\bigotimes_z\mathcal P_z^{\operatorname{length}_z(Z)}$，得证。若 $L$ 对称，$c_1(L)^n$ 在反演下不变，其点和至多二阶，乘 $2^n$ 后为零。

举例而言，主极化阿贝尔曲面取对称主极化 $L$，每一光滑 $D\in |2L|$ 给出 $r=8$，$Y^8$ 的余维八有理霍奇直线在和为零的余维二纤维上有支撑。已有的是 $N^2$，离直接取零次或二次 Gysin 原像还差五个余维。
