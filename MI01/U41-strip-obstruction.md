# U41：保持定权等号的直接 $2$–$\infty$ 解析插值障碍

**仅是否证一种证法，不是 MI-01 反例。** 固定任意 $p>2$，取充分小的 $0<u<1$，
$$
 Z=(1+u)^p+(1-u)^p,\quad V=Z^{-1/p}\begin{pmatrix}1&u\\u&1\end{pmatrix},
 \qquad w_{ij}=V_{ij}(V^{p-1})_{ij},\quad \lambda_{ij}=w_{ij}/V_{ij}^p .
$$
$\sum w_{ij}=1$，全部权正。目标定权映射为
$F_\theta(x)=(\lambda_{ij}^{-1/p} x_{ij})_{ij}$，
$\theta=2/p$。不存在闭带 $0\le\operatorname{Re} z\le1$ 上有界连续、内点全纯的复线性映射族 $F_z:\mathbb C^4\to M_2(\mathbb C)$，保留此中间映射且两条边界分别为 $\ell_\infty\to S_\infty$、$\ell_2\to S_2$ 的收缩。即使允许解析混合四个坐标、只要求标量层的边界收缩也不行。没有否定别的端点、非线性方法或不同空间模型。

令 $E=2^{-1/2}\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$，$L=E^T V^p E=\operatorname{diag}(l,m)$，$\operatorname{tr}L=1$。设上述族存在，写 $A_{ij}(z)=E^T F_z(e_{ij})E$，
$$
 B_{ij}(z)=L^{-z/2} w_{ij}^{z/2} A_{ij}(z).
$$
函数 $\operatorname{tr} L\sum B_{ij}(z)$ 两边界模至多一（Schatten 对偶及 $\sum w_{ij}=1$），在 $\theta$ 处等于一，故由三线定理和最大模原理恒为一。在虚轴上 $\sum x_{ij}B_{ij}$ 对 $|x_{ij}|\le1$ 为收缩，且 $\sum B_{ij}=I$（以满秩密度 $L$ 取迹等号）。因此每个 $B_{ij}$ 在虚轴上正半定：对任意单位向量取矩阵元，四个复数之和为一且绝对值之和至多一。故可由 $B_{ij}(-\bar z)=B_{ij}(z)^*$ 反射到带 $|\operatorname{Re}z|\le1$。

置 $B=(B_{12}-B_{21})/\sqrt{2 w_{12}}$（$w_{12}=w_{21}$），以 $[B]_{ij}$ 表其矩阵元。右边界 $\|L^{1/2}B\|_2\le1$，故
$$
 f(z)=\frac{(lm)^{1/4}}{\sqrt2}
 \left[(m/l)^{z/4}[B]_{21}-(l/m)^{z/4}[B]_{12}\right]
$$
在右边界模至多一。由反射 $f(-\bar z)=-\overline{f(z)}$，故左边界亦然。奇部 $g(z)=(f(z)-f(-z))/2$ 在带中模至多一，$g(0)=0$。因 $f(\theta)$ 为实数，带到圆盘的映射 $\tan(\pi z/4)$ 和 Schwarz 引理给 $|f(\theta)|=|g(\theta)|\le \tan(\pi/(2p))$。但直接代入中间映射得
$$
 |f(\theta)|^2=\frac{V_{12}^2}{w_{12}}(lm)^{(1-\theta)/2}
 =\frac{2u(1-u^2)^{(p-2)/2}}{(1+u)^{p-1}-(1-u)^{p-1}}
 \longrightarrow\frac1{p-1}>\tan^2(\pi/(2p)).
$$
末步等价于 $\sin^2(\pi/(2p))<1/p$，由 $\sin^2 x$ 在 $[0,\pi/4]$ 上严格凸、函数图像在端点弦下即得。矛盾。
