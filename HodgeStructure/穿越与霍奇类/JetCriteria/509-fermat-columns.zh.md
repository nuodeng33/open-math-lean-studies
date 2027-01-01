# 509　固定费马目标上的六列，先选实际代表再看交型

沿 [504](./504-fermat-affine.zh.md) 与 [508](./508-curve-suspension.zh.md)。令
$$
        L=\left\{\int_C \beta\big|_{M\times E}:
                     \beta\in\operatorname{cl}\mathrm{CH}^r
                                   (Z_0\times E)_{\mathbf Q}\right\}
                                     \ \subset\ H^N(M,\mathbf Q).
$$
它是加法有理子空间，且由主册 W1593，
$$
                               \pi L=\epsilon(B).
$$
不可先把 $L$ 换成 $\pi L$ 来检验混合杯积。

**工作定理。** 固定 $H^1(F,\mathbf Q)$ 的任意有理基 $\lambda_1,\ldots,\lambda_6$。对六枚给定 $\xi_i\in H^N(M,\mathbf Q)$，以下等价。

1. 存在同一张满足 $a^4+b^4+\sum U_jV_j=1$ 的实正则复值表 $\Phi$ 和同一 $l\in\mathbf Q^\times$，使 $\Phi^*i_*\lambda_j=l\,\xi_j$，$1\le j\le6$。
2. 每个 $\xi_j$ 都在 $L$ 中，且 $\xi_i\smile\xi_j=0$ 对所有 $i,j$ 成立。

因而若只给一枚固定的非零 $\lambda\in H^1(F,\mathbf Q)$，用它单独读取再经 $\pi$ 就已取得 $\epsilon(B)$ 的每一条有理方向。无需事前选出某一枚特定的椭圆或实周期。取 504 的 $\gamma$ 时，[506](./506-fermat-one.zh.md) 还保持该处的符号、开管及标量式。

## 一　六列能独立取实际来源

按 508，杯积条件之外恰须给对应六列在 $Z_0\times F$ 上的实际来源。若已有来源，则可以对 $F$ 端应用 504 的三张椭圆商图。它们的拉回一次共同满到 $H^1(F)$。每张 $E$ 上，用 $[C]^\vee$ 和它的 $J^*$ 拉回，恰为一次的有理基。故取任意一列都能由有理系数、曲线端投影及 $J$ 的图、最后沿 $C$ 积分得到。每项都落在 $L$。

反向，对给定 $w\in L$，取相应的实际循环，先用曲线一次对角去掉其它项。在 $Z_0\times E$ 上将该循环与其共轭的 $(-1)^r$ 倍相加。这里在 $Z_0$ 上取实结构，在 $E$ 上取复共轭。第一项沿 $M$ 限制时实结构逐点固定，曲线一次则投到共轭不变部分。所以按 [485 第一节](./485-quartic-elliptic.zh.md)，限制到 $M\times E$ 后恰为 $2w\boxtimes\lambda_+$。沿 $E$ 再取 $J$ 的拉回，便可给任意 $w\boxtimes\eta$，$\eta\in H^1(E,\mathbf Q)$。再使用三枚商图拉回，得到 $M\times F$ 的任一份 $w\boxtimes\mu$，$\mu\in H^1(F,\mathbf Q)$。用配对的对偶基逐列相加即完成。应用 508 得所述定理。

## 二　投影后可否同时读回的线性代数

给一张表 $A:D\to\epsilon(B)$，$D=H^1(F,\mathbf Q)$。想在允许同一整体倍数的条件下实现的是投影后的六列。由前述结论，只须判断 $A$ 有无一份在 $L$ 中像全迷向的提升。

记奇次交型为 $\langle\ ,\ \rangle$，令 $K=\ker(\pi|_L)$，$R$ 为 $K$ 上交型的根基。选 $K=K_0\oplus R$，其中 $K_0$ 上交型非退化，维数 $2b$。允许 $b=0$。把一份提升的 $K_0$ 正交分量扣掉，得
$$
               T:D\to L\cap K_0^\perp,\quad
                 \pi T=A,\qquad
               a:D\to R^*,\quad a(x)(z)=\langle T x,z\rangle .
$$
令 $J_0=\ker a$。则**充要条件**为
$$
             \operatorname{rank}\big(\langle T -,T -\rangle|_{J_0}\big)
                                      \ \le\ 2b .                           \tag{1}
$$
在固定 $K_0$ 后，另一份这样的 $T$ 与原来只差 $R$ 值表，故 $J_0$ 和所用限制交型不受影响。

任一新提升为 $T+B+C$，其中 $B:D\to K_0$，$C:D\to R$。所带交型为
$$
        \langle Tx,Ty\rangle+\langle Bx,By\rangle+
                                    a(x)(Cy)-a(y)(Cx).
$$
在 $J_0$ 上末两项消去，故 (1) 必要。反之若 (1) 成立，可先在 $J_0$ 上选 $B$，使其交型为第一项的负值。只须将所给交替型模根基后以辛基嵌入 $K_0$，无需任何开方。向 $D$ 任意延拓 $B$。

现在余下须用 $C$ 补的交替型 $U$ 在 $J_0\times J_0$ 上为零。取 $D=J_0\oplus D_1$，由 $a|_{D_1}$ 单，故 $R\to D_1^*$ 满。对 $y\in J_0$ 选 $Cy$ 使 $a(x)(Cy)=U(x,y)$ 对 $x\in D_1$ 成立。对 $y\in D_1$ 则改为 $a(x)(Cy)=U(x,y)/2$。可按固定有理右逆作线性选取。所得末两项恰为 $U$，故提升全迷向。证毕。

(1) 的使用边界是先知道 $L$ 的实际像。它没有给出 $L$ 中未识别方向的代数来源。
