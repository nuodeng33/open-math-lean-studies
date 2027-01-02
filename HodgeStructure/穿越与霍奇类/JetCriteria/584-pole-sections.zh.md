# 584　让截面在最外环带只付局部价格

沿用 [第 583 页](./583-pole-line.zh.md)。对 $R\ge2$，在 $U_{8R}$ 上以
$$
                      \int |f|_{h_R}^2\,\rho^2 dV_\omega
$$
作全纯截面的 Hilbert 范数平方。有一份有限正交归一组 $f_1,\ldots,f_M$，在 $\rho\le2R$ 上从不共同取零，且对 $x$ 的 $r=\rho(x)$ 有
$$
            \left|\log\sum_{j=1}^M|f_j(x)|_{h_R}^2\right|
                          \le C\,[T+\eta r+\log(2R/r)].                       \tag{1}
$$
不需同时给 $M$ 一个上界。

## 一　点值的下界

在齐次坐标空间写 $x=[a]$，$\|a\|=1,\ s(a)=a_0$。对 $y=[b]\in U_{8R}$ 用如下函数
$$
          G_x(y)=\log\left(1-\frac{|a^\dagger b|^2}{\|b\|^2}
                           +\left|1-\frac{a_0\,a^\dagger b}{b_0}\right|^2\right).
$$
第一项与第二项合成的正弦平方是若干线性式模方和除以 $\|b\|^2$。其对数满足 $P\log(\cdot)\ge-C\omega$。末项为全纯函数模方，故 $P G_x\ge-C\omega$，可由对数和的凸性或同一局部势直接看出。另有
$$
             G_x\le C+2\log(2R/r).
$$
在上一页的缩放盒内，取以 $x$ 为零点的缩放坐标 $\xi$，在统一大小的小盒内 $G_x=\log|\xi|^2+O(1)$。前面正弦项控制未缩放的坐标差，尤其全部切向差。末项在定下 $b$ 的局部标架后控制法向差乘 $r$ 减去一个至多为未缩放坐标差常数倍的量。具体地 $b_0-a_0 a^\dagger b$ 与 $b_0-b_0(x)$ 之差至多 $C|b_0(x)|\,|b-b(x)|$，而 $|b_0|\asymp 1/r$。这给双向估计。

在该盒内取上页 (2) 的全纯标架 $e$，乘截断函数 $\chi$，小盒为一，支撑于稍大盒，缩放坐标的导数有统一界。解
$$
              \bar\partial u=(\bar\partial\chi)e
$$
时加权 $e^{-nG_x}$。为明确 $L^2$ 估计，把方程读作取值 $B_v\otimes K_U^{-1}$ 的 $(n,1)$ 形式。反典范丛用 $\omega$ 给的度量，另将该张量线丛度量乘 $\rho^2 e^{-nG_x}$。固定 $C_0$ 足够大以后，Ricci 的固定有界项、$-2\omega$ 和 $nPG_x$ 的负项全被吸收，总曲率至少 $\omega_R$。$U_{8R}$ 有光滑严格 plurisubharmonic 耗尽函数，例如 $(64R^2-\rho^2)^{-1}$。应用 [Demailly 第 5 节推论 5.3](https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/analmeth.pdf#page=33)，背景度量取 $\omega_R$。亦可先在 $G_x$ 的对数内加正数，再下降取弱极限。对 $(n,0)$ 形式，度量体积与典范丛范数相消，得到
$$
     \int_{U_{8R}} |u|_{h_R}^2\rho^2 e^{-nG_x}dV_\omega
           \le \int_{U_{8R}}
                    |\bar\partial\chi|_{\omega_R}^2|e|_{h_R}^2
                               \rho^2 e^{-nG_x}dV_\omega
           \le C(R/r)e^{C(T+\eta r)} .
$$
最后只在截断的环带计算，那里 $G_x$ 有界、$\omega_R\ge c(r/R)\Omega$。解在 $x$ 旁全纯，权 $|\xi|^{-2n}$ 迫 $u(x)=0$。去掉权再损失至多 $C(2R/r)^{2n}$。所以 $f=\chi e-u$ 是整张 $U_{8R}$ 上的全纯截面，规范至单位 Hilbert 范数后，点值平方至少为 $\exp(-C[T+\eta r+\log(2R/r)])$。

## 二　上界与同一组截面

任一单位范数截面，按第 583 页的标架及 $\rho^2dV_\omega$ 的缩放界用局部均值不等式，点值平方至多 $C\exp(C[T+\eta r])$。先对每个 $x$ 取第一节的一枚截面，略放大常数使该点的下界延到一个邻域。由紧性可取有限份。对它们的线性张成取正交归一基。点值是到一条复线的线性映射，其算子范数平方正是 (1) 中对数内的和，故两界一起保留。

如果直接在全部 $U$ 上解方程，$G_x$ 的上界会随外部点趋于无穷。只在稍大的一个球上解，保住了最外层 $\log(2R/r)=O(1)$。
