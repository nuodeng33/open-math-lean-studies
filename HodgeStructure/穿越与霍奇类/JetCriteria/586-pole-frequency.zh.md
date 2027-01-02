# 586　任意余维，每偏一格至少付一个半径

设 $X,D,U,\rho,\omega,\Omega$ 如 [第 583 页](./583-pole-line.zh.md)，$1\le p\le n-p=k$，$R$ 充分大。给 $X$ 上任一纯型 $(k+h,k-h)$ 的闭形式 $\theta$，$h\ge1$，要求其类限制到 $D$ 为零。对每个只在 $U_R$ 内闭的有效解析 $k$ 维循环 $Z_R$，若它的类来自 $v\in H^{2p}(X,\mathbf R)$，则
$$
                \left|\int_X v\,\theta\right|
                       \le C_\theta R^{-h}
                           \frac{\operatorname{Vol}_{2k}(Z_R)}{R^{2k}} .         \tag{1}
$$
无须给出 $Z_R$ 的代数或解析延拓。只用类的延拓。亦允许带号实重数，右边用总绝对质量。不假定 $v$ 与 $R$ 无关。

## 一　法向同伦的反全纯导数

在光滑射影 $D$ 上用 $\partial\bar\partial$ 引理把 $\theta|_D$ 写成 $P b$。当某端次数为零而限制类为零，限制形式即零，例如对全纯型这是紧 Kähler 的调和性。将 $b$ 延为 $X$ 上的同型光滑形式，局部作系数延拓再用单位分解即可。减去这个延拓的 $P$ 后，仍记所得形式为 $\theta$。现有 $\theta|_D=0$ 逐点成立。

取 $D$ 的一个光滑管邻域，其沿零截面给出的法向分裂为复线性，例如用 Hermitian 度量的法指数映射。记法缩放 $g_t$，$0\le t\le1$，$g_1=1,\ g_0$ 为投影再嵌入。关于固定背景 $\omega$，
$$
       |dg_t|\le C,\qquad
       |\bar\partial g_t|\le C/\rho,\qquad |\partial_t g_t|\le C/\rho.
$$
确实后两项在 $D$ 上恒零，且光滑到闭的参数区间。取同伦原形式
$$
              \lambda=\int_0^1
                \iota_{\partial_t}(g^\ast\theta)\,dt,\qquad d\lambda=\theta .
$$

## 二　一次切断的逐格代价

如 [第 585 页](./585-pole-price.zh.md)，令 $\chi$ 在 $\rho\le R/2$ 为零，$\rho\ge3R/4$ 为一，$|d\chi|_\Omega\le C$。有紧支提升 $\alpha_R=\theta-d(\chi\lambda)$。在外环带取 $d\chi\wedge\lambda$ 的 $(k,k)$ 分量。原来 $k+h$ 枚全纯槽中，最多一枚遇到 $\partial_t g_t$，它本身已付 $C/R$。余者至少还有 $h-1$ 枚得送到反全纯输入上，每枚至少再付 $C/R$。若参数击中反全纯槽，代价只会更高。此处先在 $\omega$ 下估每个 $dg_t$ 及参数项，再改在较大的 $\Omega$ 下估整体余形式，最后乘入 $\Omega$ 范数有界的 $d\chi$。得到
$$
                  |(d\chi\wedge\lambda)^{k,k}|_\Omega\le C_\theta R^{-h}.
$$
$\theta$ 在 $Z_R$ 的正则部分拉回为零，故 $\int_{Z_R}\alpha_R$ 只剩该项。再用 $\omega_{\rm eucl}\ge cR^2\Omega$ 于环带，即得 (1)。即使整类不延拓，右边仍控制 $\int_{Z_R}\alpha_R$。不同大 $R$ 给出的 $\alpha_R$ 相差紧支恰当项。

## 三　对所有本原位置同时读数

例如 $n=2p$，$W=\ker(\omega:H^n(X)\to H^{n+2}(X))$。弱 Lefschetz 及 Poincaré 对偶给 $W|_D=0$。投 $v$ 到 $W$ 记为 $u$。若 $v$ 的不同延拓相差 $\omega H^{n-2}(X)$，这个投影相同。反过来这里延拓的不唯一性恰为此项，由 Gysin 和弱 Lefschetz。取有限基测试并用本原配对非退化，可得
$$
               \boxed{\quad
     \sum_{h=-p}^{p} R^{|h|}\,\|u^{p+h,p-h}\|
                   \le C\frac{\operatorname{Vol}_{2p}(Z_R)}{R^{2p}} .\quad}
$$
零格只用紧支测试及单调公式，负格取共轭。特别，对一列低于一次幂的增长，延拓类在每个非中央位置都必须以相应速度趋零。整格在这个投影后可能有任意小的非零分量，不能由此一律推出逐项恒零。
