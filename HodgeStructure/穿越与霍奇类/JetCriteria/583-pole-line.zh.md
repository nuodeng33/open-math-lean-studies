# 583　一次极点与随球半径改变的整类

考虑 [Cornalba–Griffiths 第 27 节](https://publications.ias.edu/sites/default/files/analyticcycles.pdf#page=83)的解析循环增长问题，以及工作册 1722–1727 的单球条件。以下既让球半径 $R$ 变，也让目标整类随 $R$ 变。常数只看预先选定的嵌入与度量。

## 一　实际全纯线丛

设 $X$ 光滑复射影，复维 $n\ge2$。取很丰沛 $L$ 使 $H^2(X,L)=0$，光滑 $D=(s=0)$。用 $s$ 为首坐标的射影嵌入和相应的 Fubini–Study 度量。置
$$
 U=X-D,\quad \rho=|s|^{-1}=\sqrt{1+|z|^2},\quad
 P=\mathrm i\partial\bar\partial,\quad
 \omega=P\log\rho,\quad
 \Omega=\omega+\mathrm i\partial\log\rho\wedge\bar\partial\log\rho .
$$
$\omega$ 延到 $X$ 为 Kähler 形式，并有 $P\rho=\rho\Omega$。$z$ 是 $U$ 上的仿射坐标组。写 $U_R=\{\rho<R\}$。

任意整类 $v\in H^2(X,\mathbf Z)$，记 $T=1+\|v\|,\ \eta=\|v^{0,2}\|$，只计实上同调，取固定范数。从光滑 Hermitian 线丛上选酉联络 $\nabla$，使其曲率 $F$ 代表 $v$ 且调和。由 de Rham 定理在任一初始联络上加虚值一形式即可。约定 $v$ 的代表为 $\mathrm iF/(2\pi)$。在 $X$ 上取
$$
               \bar\partial A=s F^{0,2},\qquad
                  A\in C^\infty(X,\Lambda^{0,1}\otimes L).
$$
因本页的消失假设可解。只须在有限维来源逐基选解，故 $\|A\|_{C^j}\le C_j\eta$。在 $U$ 上改用
$$
                \nabla'=\nabla-A/s+\overline{A/s}.
$$
这是酉联络且曲率 $F'$ 为 $(1,1)$，从而定义了实际全纯线丛，记为 $B_v$。有双侧形式估计
$$
                  -C(T\omega+\eta\rho\,\Omega)
           \ \le\ \mathrm i F'\ \le\ C(T\omega+\eta\rho\,\Omega).              \tag{1}
$$
确实对 $A/s$ 求导时，微分击中 $A$ 的代价至多 $C\eta\rho\,\omega$，击中 $s$ 时另有 $d\log\rho$，由平方和控制。这一步把极点系数压到 $\eta$，无须用 $T$ 支付该项。

## 二　沿 $D$ 的局部标架

在 $\rho\asymp r,\ r\ge1$ 的环带，取有限多个坐标盒及其稍大邻盒，数量有统一上界。在 $D$ 附近用 $s$ 在局部标架内的函数 $w$ 作法坐标，把 $w$ 变成 $rw$，其余 $n-1$ 维维持原尺度。$|rw|$ 夹在两个正常数之间。对 $\rho$ 有界的部分用普通坐标盒。紧性与固定比例的环带保证可取固定的缩小量和统一数量。下文的盒均可再按一个固定常数细分。

在这些坐标中，$\Omega$ 与单位度量双侧可比，$\rho^2\,dV_\omega$ 与通常体积双侧可比，$\partial\bar\partial|z|^2$ 乘 $\mathrm i$ 后至多为 $C r^2$ 倍单位度量。在 $\rho<8R$，取
$$
       h_R=h_0\exp\{-C_0[T\log\rho+\eta\rho+\rho/R]\},\qquad
       \omega_R=\omega+P(\rho/R).
$$
$h_0$ 为初始 Hermitian 度量。足够大且固定的 $C_0$ 使 $\mathrm i\Theta(B_v,h_R)$ 支配任意预定常数倍的 $\omega_R$。在中心 $x$ 满足 $\rho(x)=r\le2R$ 的适当盒内有全纯标架 $e$，使
$$
                 |\log|e|_{h_R}^2|\le C(T+\eta r).                          \tag{2}
$$
可按如下方式取。先在原坐标凸盒的光滑酉标架中把 $\nabla$ 作径向规范，其一形式由 $F$ 沿径向积分给出，各阶范数 $O_j(T)$。换尺度后仍有此界。再加 $-A/s+\overline{A/s}$，各阶范数至多另加 $C_j\eta r$。在稍小多圆盘内解该联络的标量 $\bar\partial$ 方程，指数化得全纯标架。用各坐标的 Cauchy–Green 积分逐次求解即可，所需有限阶输入均已有界。最后乘一个常数消去 $T\log r$ 的常数项。余下的 $\log(\rho/r)$ 一致有界，得到 (2)。

关键是 (2) 在各固定比例的盒内达成。下一页用沿边界变尺度的极点，防止取全局截面时在最外层另付 $\log R$。
