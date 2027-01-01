# 计数到一个给定几何费用。整张小开部上的分布律

固定[第 202](./202-dense-two-widths.zh.md)及[206](./206-all-elliptic-maps.zh.md)份的选择，令 $a=2e-1,\ c=e-1,\ R=3e-2$。在参数开部 $B$ 内，取任一相对紧的半代数区域 $\Omega$，也允许在局部解析坐标中取相对紧的全局次解析区域。记
$$
             N_\Omega(D)=\#\{t\in\Omega:
                        t\text{ 是高宽度参数},\ d(t)\le D\}.
$$
计每个参数一次，不计映射的个数。存在整张 $B$ 上的光滑严格正测度 $\mu$，使
$$
              \boxed{\quad
                 N_\Omega(D)=\mu(\Omega)D^R+O_\Omega(D^{R-1/2}).
              \quad}                                                 \tag{1}
$$
$\mu$ 有直接的局部积分式，并可用下一份的有限矩阵式求出。这里不主张误差对接近碰撞边界的开部一致。

## 1. 将参数重数变成格点的局部逆像数

在相对紧的单连通图内平坦标记 $\Lambda$ 和 $V$，令
$$
                   \pi:\mathcal A=\{(t,v):v\in A_t\}\to V,\qquad
                                  (t,v)\longmapsto v .
$$
由[第 210 份](./210-eisenstein-plane.zh.md)，取正定方向上的 $Q(v)=H(v,v)$ 作费用。固定 $H$ 的标准正交基，容许正负号。用 $dL$ 表示该基下的实 $2R$ 维 Lebesgue 测度。此测度不依赖于标准正交基，因为保持 $H$ 的变换行列式的模为一。

在
$$
       \mathcal D_\Omega=\{(t,v)\in\mathcal A:
                   t\in\Omega,\quad 0<Q(v)\le1,\quad d\pi\text{ 可逆}\}
$$
上数 $\pi$ 的纤维。图可以预先取得略大于应用区域的闭包，$\mathcal A$ 在此图上为全纯子丛。由于 $H$ 在各份 $A_t$ 正定且参数相对紧，$\mathcal D_\Omega$ 有界。这一集合及映射在实限制解析结构中可定义，因为只用到闭包邻域内的解析函数及有界变量。每个纤维离散，故有限且个数有统一上界，这是 o-minimal 单元分解直接给出的性质。于是其重数函数可以写成有限多个有界可定义集 $Z_j\subset V$ 的指示函数之和，例如按重数至少 $j$ 分层。

由[第 206 份](./206-all-elliptic-maps.zh.md)，任何实际非零整向量的来源都在微分可逆处。按第 204 份，每个高宽度参数恰有六个本原向量，费用即最小度数。$\mathcal D_\Omega$ 对单位复数缩放不变，放开费用到 $D$ 只把向量乘 $\sqrt D$。由此
$$
               6N_\Omega(D)=
                    \sum_j \#(\Lambda_{\rm prim}\cap\sqrt D Z_j).       \tag{2}
$$
这里 $\Lambda_{\rm prim}$ 按 Eisenstein 整环取本原，不按底层 $\mathbb Z$ 格取本原。

## 2. 本原格点与积分

在上述测度中格子余体积为 $(\sqrt3/2)^R$。确实，一组 $\mathcal O$ 基下 $H$ 的 Gram 行列式是实单位 $\pm1$，因为第 210 份的幺模性。因此换到标准正交基的实行列式绝对值为一。每个 Eisenstein 坐标的格子面积为 $\sqrt3/2$。

对每个 $Z_j$，用 [Barroero–Widmer，定理 1.3](https://arxiv.org/pdf/1210.5943#page=5) 于缩放族 $sZ_j$，$s\ge1$，有
$$
        \#(\Lambda\cap sZ_j)
      = \frac{s^{2R}{\rm vol}(Z_j)}{(\sqrt3/2)^R}
                                           +O_\Omega(s^{2R-1}).
$$
因为所有低维投影体积至多按相应次数增长。$Z_j$ 不含零。若向量能被理想 $(\alpha)$ 整除，则除掉 $\alpha$ 后归入 $\sqrt{D/|\alpha|^2}Z_j$，因为相位不影响重数。且非零格向量的 $Q$ 若为正则至少为一，故只须对范数至多 $D$ 的非零整理想求和。代入理想的 Möbius 反演，主项乘 $1/\zeta_K(R)$，总误差仍为 $O_\Omega(D^{R-1/2})$。确实各误差乘 $(N\mathfrak a)^{-(R-1/2)}$ 后绝对可和，主项延伸到无穷所添尾部也由同样的级数控制。

由局部变量替换，$\sum_j{\rm vol}(Z_j)=\int_{\mathcal D_\Omega}\pi^*dL$。故
$$
                \mu(\Omega)=
       \frac{\displaystyle\int_{\mathcal D_\Omega}\pi^*dL}
                         {6\,(\sqrt3/2)^R\zeta_K(R)} .                \tag{3}
$$
平坦标记的过渡保持格子与 $H$，所以各图公式相容。在相对紧的区域上只须作有限个坐标图分割即可。这里把 $d\pi$ 不可逆部分添回去也不改积分，因为其体积行列式为零。每个底点的正球中都有使 $d\pi$ 可逆的向量，见第 202 份。故所得密度处处严格正。光滑性也由下一份的显式公式给出。

这种计数与霍奇轨迹等分布问题有关，参见 [Tayou–Tholozan 的 Equidistribution of Hodge loci II](https://math.dartmouth.edu/~stayou/Equidistribution.pdf)。本页单独使用同一张有限维格子、实际映射费用及有界可定义区域的格点估计，未将其它变分的计数结论直接套到这里。
