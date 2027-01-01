# 257　好处的分歧值能移动时，二次横截性自动消去法函数在分歧点的全部代价

工作手证。目标是直接处理一个给定的有理霍奇类，不预先要求 [255](./255-incidence-window.md) 的秩不等式。这里用一条辅助曲线，同时让这条曲线本身变动。结果的关键是只需每个好分歧值分别能动，不要求互相独立，也不限分歧阶。

## 一　变分输入与结论

$C$ 为光滑连通射影曲线，$C^\circ=C\setminus\Sigma$。给 $C^\circ$ 上一份可偏极纯有理变分 $\mathbb V$，权为 $-1$，带非退化交错霍奇配对 $Q:\mathbb V\otimes\mathbb V\to\mathbb Q(1)$。在 $\Sigma$ 处假定幺幂。对 Deligne 延拓上各级记 $E_j=\mathrm{Gr}_F^j$，将 Higgs 场记为 $\theta$。要求

1. $\theta_0:E_0\to E_{-1}\otimes\Omega^1_C(\log\Sigma)$ 是向量丛同构，包括边界的对数纤维。
2. $\theta_{-1}:E_{-1}\to E_{-2}\otimes\Omega^1_C(\log\Sigma)$ 在一般点为单射。

取光滑复参数底 $P$ 上一族光滑连通射影曲线 $\mathcal B\to P$ 和一枚态射 $\phi:\mathcal B\to C$，每条纤维上的 $\phi_s:B_s\to C$ 非常值。约定在所考察的 $s$ 处，对 $\phi_s$ 的每一枚落到 $C^\circ$ 的分歧点 $b$，**总微分 $d\phi_b$ 满射**。在 $\phi_s^{-1}\Sigma$ 上完全不要求这一点。设在 $\phi^{-1}C^\circ$ 或所考察纤维开部的邻域上有扩张变分
$$
                  0\to\phi^*\mathbb V\to\mathbb E\to\mathbb Q\to0 .
$$

只须它在 $B_s^\circ=\phi_s^{-1} C^\circ$ 上可容许，并在每个删点穿孔小盘上为有理局部系统分裂。写 $j_s:B_s^\circ\hookrightarrow B_s$，令
$$
     t\in H^1(B_s,j_{s*}\phi_s^*\mathbb V)
$$
为这份扩张的类。则
$$
                              Q(t,t)=0 .                               \tag{1}
$$
两份或多份扩张还可先线性组合再极化。特别在 [245](./245-smooth-lifts.md) 的几何高度非零时，这使原来的无检出假设不可能。

## 二　在每个点解同一份中间方程

沿 $B_s$，求局部全纯提升 $v\in F^0\overline{\mathbb E}$，映到一，并要求
$$
   \nabla v\text{ 无极点},\qquad
        \beta_v=\nabla v\bmod F^0\overline{\phi_s^*\mathbb V}=0 .        \tag{2}
$$
在远离边界和分歧处，任取局部全纯提升，沿 $F^0\phi_s^*\mathbb V$ 修改时 $\beta$ 恰加上 $\phi_s^*\theta_0$ 在所选截面上的作用（含底微分）。故由第一条可解。

在好分歧点，必须在**总底**上选初始的全纯 $F^0$ 提升 $v$。记相应的 $\beta=\nabla v\bmod F^0$。平坦性或 Higgs 可积性给
$$
       \phi^*\theta_{-1}\wedge \beta=0 .
$$
细看，$\nabla v$ 已在 $F^{-1}\phi^*\mathbb V$ 内，对它再用联络后模去 $F^{-1}$，只剩上述 Higgs 项。令 $y$ 为 $C^\circ$ 局部坐标。由第二条在稠密开部有
$$
                         d(y\circ\phi)\wedge\beta=0
$$
故作为全纯向量值形式处处都成立。

总微分满射使 $y\circ\phi$ 本身可作一枚坐标，所以 $\beta=w\,d(y\circ\phi)$，$w$ 为全纯截面。沿 $B_s$ 限制，在分歧阶 $e$ 的点这自动含 $e-1$ 重零点。由未乘底微分前的 $\theta_0$ 同构选修正，(2) 在整盘成立。即使 $\theta_{-1}$ 在该点自身降秩也无妨。若好分歧值保持固定，不能直接作这步除法。

最后考虑 $\phi_s^{-1}\Sigma$。按 [241](./241-regular-pairing.md) 的单支情形，可选局部全纯 $F^0$ 提升 $v$ 在中心被留数杀掉。因为当地有平坦提升，极限混合霍奇结构中的单值对数核向常数商满，过滤严格后在 $F^0$ 中仍满。于是 $\beta_v$ 是普通全纯一形式。若底坐标为 $z$，则对数 Higgs 箭头在基变换后仍是同构，因 $d\log y=e\,d\log z$ 加正则项，其中 $e\ne0$。故可沿 $z F^0\overline{\phi_s^*\mathbb V}$ 修正 $\beta_v$ 至零。所取修正在中心为零，不会重新引入极点。

用这些局部提升及光滑单位分解作出全局光滑提升，$\beta$ 仍然为零。由 [245 的积分式](./245-smooth-lifts.md) 得 (1)。也可不用光滑截面。此时各 $\nabla v_i$ 及各 $v_i-v_j$ 都落在 $F^0$，在普通 Čech–de Rham 代表上每一处 $Q$ 配对已经为零。

本页的核心是把一枚曲线上的高阶整除性从总底的**一次平坦方程**推出。下面用到这一点时，原始假设为给定有理霍奇类，仅在很一般参数借霍奇轨迹的代数性取得总底上的扩张。
