# 483　从两张矩阵到一枚标量和一张四次式

沿主册 W1610。$Y$ 是光滑连通单连通复射影簇，$N=\dim Y=2r-1$。记 $M=Y(\mathbf C)$，实代数模型为 $\operatorname{Res}_{\mathbf C/\mathbf R}Y$，复化为 $Z_0=Y\times\bar Y$，实圈仍用 $C=E(\mathbf R)$，$E:y^2=x^3+x$。先取 $N\ge5$，即 $r\ge3$。实正则的复值函数沿用主册口径，实部与虚部在每一实点处为分母非零的有理函数。

**工作定理。** 对每个 $0\ne u\in P$，下列两项等价。

1. $u\in\epsilon(B)$，即为主册 W1593 中的实际投影读数。
2. 存在 $M$ 上实正则的复值函数 $s,z,a_j,b_j\ (1\le j\le r-1)$，满足
$$
                z^2+\sum_{j=1}^{r-1} a_j b_j=s^4-4,\qquad
                  s(M)\cap(-\infty,-\sqrt2]=\varnothing .                  \tag{1}
$$
定义 $v_{2j-1}=(a_j+b_j)/2,\ v_{2j}=(a_j-b_j)/(2\mathrm i),\ v_N=z$。取 $N$ 张 $2^{r-1}$ 阶 Hermite Clifford 矩阵 $\Gamma_j$，各平方为一，两两反交换。以下一张表满足
$$
         X=(s^2 1+\textstyle\sum v_j\Gamma_j)/2,\qquad H=sX,\qquad
                         \pi\chi_N(X)\in\mathbf Q^\times u .               \tag{2}
$$

反向构造中还可要求 $a=(a_j)$ 横截零。由这里的固定尺寸上界不推出主册 W1617 的单一正根条件，事实上本表上的一般特征值有额外重数。

## 一　标量式的作用

$\Gamma_j$ 可由主册 W1597 的 Pauli 递推取到，取 $r-1$ 对再加末份。令 $L=\sum v_j\Gamma_j$，则 $L^2=(s^4-4)1$，故
$$
                X^{-1}=(s^2 1-L)/2,\qquad X+X^{-1}=s^2 1 .
$$
从而 $H$ 与 $X$ 交换，$H^2=X^3+X$。正实根 $\lambda$ 出现时 $s^2=\lambda+\lambda^{-1}\ge2$，由避射线条件只能取正实 $s$，故 $H$ 的相应特征值为正。主册 W1611 即给第二项推第一项。即使 $L$ 平方零也没有问题。

在 $a=0$ 上令
$$
                 x=(s^2+z)/2,\qquad y=sx .
$$
这给到 $E-\{p,o\}$ 的一份映射，其中 $p=(0,0)$、$o$ 为无穷点。其逆变换是 $s=y/x,\ z=x-1/x$。恰在 $s\in(-\infty,-\sqrt2]$ 时，$x$ 正实且 $y<0$，即落在 $C_-$ 的内部。因此对 $a=0$ 而言，(1) 的开条件就是这份椭圆映射避开整条闭负弧 $C_-$。

## 二　只读一次圆周

若 $a$ 在实流形上横截零，记 $i:D=a^{-1}(0)\hookrightarrow M$，法向按有序复坐标 $a$ 定向。令 $\lambda\in H^1(\mathbf C^\times,\mathbf Z)$ 是正向圆周生成元。则
$$
                          \chi_N(X)=\pm i_* x^*\lambda .                    \tag{3}
$$
这里 $x$ 是第一节的椭圆坐标，符号仅依赖固定的球面取向、矩阵与粘合约定。

证明可在更大的光滑仿射二次曲面
$$
             Q=\big\{(t,v):t^2-\textstyle\sum v_j^2/4=1\big\}
$$
上作。按 $w_0=t,\ w_j=\mathrm i v_j/2$ 改坐标，$Q$ 形变收缩到实单位 $N$ 球；确实 $w=p+\mathrm i q$ 时 $p\perp q$，$|p|^2=1+|q|^2$，缩小 $q$ 后按比例调整 $p$ 即可。通用矩阵 $t1+\sum v_j\Gamma_j/2$ 在实球上等于
$$
                         w_0 1-\mathrm i\sum w_j\Gamma_j .
$$
其奇次陈特征是整定向类至符号。把它记为 $U(w)$，则球面悬挂上的投影对角块为 $(1\pm t')1/2$，上下非对角块为 $U(w)^*/2,U(w)/2$，其中 $|w|^2+(t')^2=1$。直接相乘，这就是主册 W1597 的 Clifford 投影，各张 Hermite 生成元反交换，全部乘积是 $\pm\mathrm i^r1$。赤道过渡是 $U$ 或其逆。沿圆周的粘合是这份球面丛沿 $S^N\times C\to S^N\wedge C$ 的拉回至符号，因 $U(1,0,\dots,0)=1$。故按 W1610 的约定也得同一生成元。

另一方面，$Q$ 内 $v_{2j-1}+\mathrm i v_{2j}=0$ 的闭子簇同构于 $\mathbf C^\times\times\mathbf C^{r-1}$，第一坐标为 $x=t+v_N/2$。它与实单位球横截相交于 $w_0,w_N$ 的单位圆，而 $x=w_0-\mathrm i w_N$ 在此绕一次。故 $x^*\lambda$ 的 Gysin 也是同一生成元至符号。经 $(t,v)=(s^2/2,v)$ 横截拉回即得 (3)。下几页从实际代数输入构造 (1)，并通过 (3) 确认读数。
