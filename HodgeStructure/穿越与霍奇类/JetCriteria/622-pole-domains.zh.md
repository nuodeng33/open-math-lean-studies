# 622　每个换道点都能切换至新的 Kummer 片

取 K3 整二次格 $\Lambda_{\rm K3}$，签名 $(3,19)$。用有标记的周期，正二平面给定定向。取 $d'\ge160$，先在一张乘积型 Kummer 曲面 $S_0=\operatorname{Km}(E\times E)$ 上选本原丰沛 $h_0$，平方 $2d'$，取 $E$ 为有复乘的椭圆。存在性由 [Debarre–Macrì 命题 3.1](https://perso.imj-prg.fr/wp-content/uploads/debarre-pub/67.pdf#page=6)，其条件是阿贝尔面有主极化，积的极化足够。$S_0$ 的正周期面 $P_0$ 是有理的，因为 $E\times E$ 的除子秩四。工作在 $h_0^\perp$ 内极化周期域的一枚小开片 $\Omega$，通过 $P_0$。使用局部极化 Torelli 及完整嵌入的光滑 Hilbert 族，以期作为各点上的实际 K3 曲面。

## 一　恰用真 Kummer 曲面

称 $P\in\Omega$ 为换道点，若 $P$ 有理且相应的 K3 为 Kummer。记其中一份 Kummer 表示给出的有理六空间为 $V_0\subset\Lambda_{\rm K3,\mathbf Q}$，签名 $(3,3)$，由阿贝尔曲面上二次经 $q_*p^*$ 得到，包含 $P$。其对应整嵌入是 $\mathbb U(2)^3$。对于每个在 $P$ 上逐点恒等的整格等距 $g$，令
$$
              L_g=g V_0\cap h_0^\perp,\qquad
              B_g=\{P'\in\Omega:P'\subset L_{g,\mathbf R}\}.
$$
因 $g V_0$ 的正交补负定，$h_0$ 在 $g V_0$ 上的投影正，故 $L_g$ 的签名是 $(2,3)$。$B_g$ 在 $P$ 附近为三复维子域，只取含此点的小开部。

这张片上的每一点仍是 Kummer 曲面的周期，见 [Huybrechts 第三章第 50 页](https://www.math.uni-bonn.de/people/huybrech/K3Global.pdf#page=50) 的整嵌入说明及[全局 Torelli 定理 7.5.3](https://www.math.uni-bonn.de/people/huybrech/K3Global.pdf#page=135)。具体说，先用 $g^{-1}$ 把周期送入原来的六空间。二阶外幂中的周期线自平方为零，故是可分解二向量，其与共轭的非零积给复环面的一次结构，得到一份 Kummer 周期。因已有射影 K3 与其整霍奇等距，环面也射影，可由在六空间中有正有理 $(1,1)$ 类看出。全局 Torelli 只用到无标记同构，不要求 $g$ 保丰沛锥。$B_g$ 中有理正面稠密，由有理 Grassmann 坐标直接可见。其上底阿贝尔曲面除子秩四，故必同构于两张同源复乘椭圆之积，见 [Shioda–Mitani 的结论，Schütt–Shioda §13.2](https://arxiv.org/pdf/0907.0298#page=73)。因此每一枚有理端点可用 [619](./619-pole-whole.zh.md)。

## 二　通过同一点的切向并稠密到足够逐步避开

写 $W=P^\perp$，签名 $(1,19)$。固定 $P$ 的整等距在 $W$ 上的 Zariski 闭包包含 $\mathrm{SO}(W)$。以下给一个短证，避免要求某个固定丰沛锥的自同构群大。

K3 格含 $\mathbb U^3$，取其中三维全各向同性有理空间。与 $W$ 相交至少一维。选非零交向量 $e$，再在 $W$ 内取各向同性 $f$，使 $(e,f)=1$，令 $W'$ 为双曲平面的正交补。对各有理 $u\in W'$ 作
$$
       a e+b f+v\longmapsto
           (a-(u,v)-b(u,u)/2)e+b f+v+b u .
$$
这是等距，沿 $P$ 以恒等延拓。将 $u$ 换成充分可整除的整数倍，它和逆在固定 K3 格上都整。于是闭包含整条单参数族，用 $f,e$ 对调也如此。李代数因此含 $e\wedge W'$、$f\wedge W'$，作括号得 $e\wedge f$ 和 $\bigwedge^2 W'$，正好全部。

在 $P$ 的切空间内，$B_g$ 的实切空间为
$$
        \operatorname{Hom}_{\mathbf R}(P_{\mathbf R},
                         (g(V_0\cap W))_{\mathbf R}\cap h_0^\perp).
$$
$V_0\cap W$ 签名 $(1,3)$。让 $g$ 在实特殊正交群内连续取值时，与 $h_0^\perp$ 的交可取遍 $W\cap h_0^\perp$ 内的每个实三空间，只须将前者送至给定三空间与 $\mathbf R h_0$ 的直和。对整的 $g$，所得三空间因此在实 Grassmann 簇中 Zariski 稠密。确实交的维数恒为三，该取交是秩恒定开部上的代数映射。任一对实切向值均同含于某个三空间，故以上实切空间的并 Zariski 稠密于整个实切空间。这里没有要求这些三空间在通常实拓扑中稠密。

因而给任一应避开的局部真闭实解析子集，若 $P$ 已在其中，取一枚定义方程在此点的最低非零 Taylor 齐次项。必有一份上述 $B_g$ 使该齐次项在其切空间上的限制非零。故此片有任意接近 $P$ 的有理换道点在禁集以外。若 $P$ 已在外面，任取一份片即可。$B_g$ 可以先固定，之后再决定下一步移动多小。
