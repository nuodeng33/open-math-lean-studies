# 192　从实际运动中取出带支撑的一阶微分形式

沿[187](../SpinVelocity/187-trace.md)继续。分歧时光靠速度相加不足，因为法向坐标的高次幂与系数的微分也能留下读数。这里使用有支撑的代数 Hodge 上同调，所有微分相对于复数。形式参数 t 的一阶计算只用连续微分。

取光滑 X，维数 D，中央余维 c 的闭集 W 是 c 枚方程切出的约化完全交。写 $W=Y\cup Z$，其中 $Y^\circ=Y\setminus Z$ 光滑不可约，令 $U=X\setminus Z$。设 $\mathcal X$ 为 X 在 $R=\mathbb C[[t]]$ 上的光滑射影提升，$\mathcal W$ 为 W 的一份平坦完全交提升。取 $\mathcal D\subset\mathcal X$ 为相对整闭子簇，对 R 平坦，中央基本循环支撑在 W，且 Y 上的重数是 y。假设 $\mathcal X$ 及 $\mathcal W$ 来自光滑代数族及其相对完全交。下面应用时，环境就是[186 的弧](../186-同一个K3候选何时能在变形中继续检出.md)所用的双平面族或它乘一份射影空间。方程由环境齐次坐标给出，故满足此条件。

## 一　中央类的一个绝对提升

设 $\mathcal E^c$ 为中央绝对 c 次形式，记作
$$
   0\to\Omega_X^{c-1}\xrightarrow{dt\wedge}
       \mathcal E^c\to\Omega_X^c\to0,\qquad
     \mathcal E^c=\bigwedge^c(\Omega_{\mathcal X_1/\mathbb C}|_X).
                                                                    \tag{1}
$$

这里 $\mathcal X_1$ 是模 $t^2$ 的一次底。扩张类就是 Kodaira–Spencer 类 $\kappa$ 在外幂的作用，连接映射为 $\iota_\kappa$，差一个不影响消失性的统一号。可由局部劈开后过渡图的一阶导数直接读出。

存在
$$
             b\in H^c_W(X,\mathcal E^c)
$$
映到中央循环 $[\mathcal D_0]-y[W]$ 的支撑类。说明其构造，后续要用这份特定的 b。

在原代数参数底上取 $\mathcal D$ 所用 Hilbert 多项式的相对 Hilbert 概形。取 $\operatorname{Spec}R$ 的泛点像的约化闭包再作解消，得到光滑代数底 B。因解消在泛点上同构且适当，原弧提升到 B，令 o 为它的闭点像。取环境族 $\mathcal X_B$ 及两份平坦子概形 $\mathcal D_B,\mathcal W_B$。必要时限制到 o 的开邻域。参数中也可一开始就包含完全交的各份方程。

在光滑总空间上取两份子概形的带支撑循环类之差，系数分别是 $1,-y$。采用 [Chatzistamatiou–Rülling 命题 3.1.1、描述 3.1.3 与定理 3.1.5](https://arxiv.org/pdf/0911.3599#page=41) 的局部基本类及其与拉回、推前的相容性。这里用的是第三节对任意完美域的 Hodge 上同调，适用于复数。先将微分层限制到中央，再沿弧的一阶导数映到 (1) 的中项，得到 b。

具体地，带支撑类可以先以到中央推前形式层的自然映射作用，再用闭嵌入的支撑上同调识别。若直接投到 $\Omega_X^c$，得到的是通常中央拉回。两份族平坦使精细拉回正好等于中央基本循环，所以它确实给出指定的类。没有要求这两份子概形在 o 处光滑。

## 二　剩余分量上的唯一差

在 U 内投到 $\Omega_U^c$ 后的两份循环类抵消。因支撑余维为 c，(1) 的带支撑长正合列及低次消失给**唯一**
$$
             \omega\in H^c_{Y^\circ}(U,\Omega_U^{c-1}),\qquad
                        b|_U=dt\wedge\omega .                      \tag{2}
$$
这里整个群等于局部上同调层的全局截面。仍因余维，限制到任何包含 Y 泛点的开部为单射。这不意味着泛点的任意表达式都能全局延拓。

若 $\omega$ 能延到 $H^c_W(X,\Omega_X^{c-1})$，就能从 b 减去 $dt$ 楔该延拓。差在 U 上为零，所以它来自 $H^c_Z(X,\mathcal E^c)$。投到普通微分层后，在 Z 上各分量的系数就是原中央循环减去 $y[W]$ 得到的系数。对此可在各泛点检查，余维至少 $c+1$ 的支撑对 c 次局部上同调没有贡献。

按[161](../SpinSupport/161-split.md)的规则将 Z 中非除子相接的组分开。不同组之间的交余维至少 $c+2$，故由支撑 Mayer–Vietoris，$H^c_Z(X,\mathcal E^c)$ 直接按组分解。于是**每组**的循环类都可在 (1) 中提升，故分别满足 $\iota_\kappa=0$。在[162](../SpinSupport/162-matchings.md)的图匹配中这会消掉全部本原读数。

## 三　允许在一份标架丛上延拓

取 $X=X_0\times\mathbf P^M$，$X_0$ 为二十一次 K3 积，Z 为图匹配并乘整个 $\mathbf P^M$。L 为每个曲面位置的 h 与最后射影极化的外积。设
$$
                      q:\widehat X=(L^{-d})^\times\to X
$$
为去掉零截面的线丛。沿相对线丛也取同样的标架，故在 $\widehat X$ 上仍有 (1) 和 b 的拉回。若 (2) 在 $\widehat X$ 上的拉回能延拓至 $q^{-1}W$ 的带支撑群，仍然会消掉原来的全部本原读数。证明如下。

第二节的证明逐字应用到 $\widehat X$，使每组中央类在收缩后拉回为零。对任意 p，按纤维乘法的权零项取
$$
     0\longrightarrow\Omega_X^p\longrightarrow
          (q_*\Omega_{\widehat X}^p)_0
                \longrightarrow\Omega_X^{p-1}\longrightarrow0 .
$$
局部多出的生成元是纤维坐标的对数微分，故连接映射为乘 $\pm d\,c_1(L)$。q 仿射，且权零项是直和项。因此各组收缩类原先已在 $c_1(L)$ 的乘法像里。取射影槽零次与每个 K3 槽本原二次后，这个像为零。确实若某个 K3 槽贡献 h，只能从该槽的零次乘来，投本原就消掉。若最后一个射影槽贡献极化，亦无法投到零次。

故仍能逐组使用[162 第二节](../SpinSupport/162-matchings.md)的单槽收缩，与原始目标读数非零矛盾。这一步只追踪中央 Hodge 类，未将标架丛上的代数循环擅自降回底空间。
