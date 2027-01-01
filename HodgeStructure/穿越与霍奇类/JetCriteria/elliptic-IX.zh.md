# 椭圆辅助曲线（九）一条稠密直线的任意长截断，固定参数维数后的最小次数

**工作手证，待复核。** 取 $g$ 维复阿贝尔簇 $G$，固定很丰沛线丛 $L$，写 $D=\int_G c_1(L)^g$。给定过零点的非恒定形式群同态
$$
                   \gamma(t)=\exp_G(tu)
$$
且其 Zariski 闭包为 $G$。令 $J_m$ 为模 $t^m$ 的像，$m\ge2$。因为 $u\ne0$，这是一份支撑于零点、长度恰好 $m$ 的曲线型闭子概形。对 $1\le k<g$，令 $\delta_k(m)$ 是包含 $J_m$ 的 $k$ 维不可约约化闭子簇 $Z\subset G$ 的最小 $L$ 次数。则
$$
                  \boxed{\quad
                   \delta_k(m)\asymp_{G,L}
                                       m^{(g-k)/g} .\quad}           \tag{1}
$$
上界可由光滑连通完全交取得相同阶，且给出的截断可以在该完全交中延长为一条真实形式弧。下界允许奇异。常数不依赖方向 $u$。该结论用于主册 W1421 的固定轨线，见下一页。

## 一　不损失次数的平移求导

设 $s\ne0$ 为 $L^d$ 的截面，$s$ 沿 $\gamma$ 的消失阶是 $M$。它有限，因为形式弧稠密。取同一次数的另一截面 $s'$ 于零点非零。考察
$$
              s(x+\gamma(t))\,s'(x-\gamma(t)).
$$

由[阿贝尔簇的立方定理，Milne §5](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=27)（亦可直接用平方定理和跷跷板原理），若 $\mu(x,y)=x+y,\delta(x,y)=x-y$，则
$$
       \mu^*L\otimes\delta^*L
         \simeq p_1^*L^2\otimes p_2^*(L\otimes[-1]^*L).
$$
无需假定 $L$ 对称。沿第二位置的形式盘固定一份线丛标架，故上面乘积的各 $t^j$ 系数成为全局截面 $s_j\in H^0(G,L^{2d})$。这一步只需模 $t^{M+1}$，沿有限基换底取截面恰为张量积。

再在第一位置代入 $x=\gamma(z)$。依 $\gamma(z)\pm\gamma(t)=\gamma(z\pm t)$ 及每次换标只多乘单位，所读得的两变量级数是
$$
                      (z+t)^M \varepsilon(z,t),\qquad
                                       \varepsilon(0,0)\ne0 .
$$

因此 $s_j$ 沿 $\gamma$ 的消失阶恰为 $M-j$，$0\le j\le M$，最低系数为非零常数乘 $\binom Mj$。得到
$$
            H^0(G,L^{2d})\longrightarrow
                    H^0(J_{M+1},L^{2d}|_{J_{M+1}})\quad\text{满},
         \qquad M+1\le h^0(G,L^{2d}).                               \tag{2}
$$
这个平移论证也直接给出一条消失阶估计。关于一般多项式向量场的消失阶可比较 [Binyamini](https://arxiv.org/abs/1406.1858)，本页还需要沿同一方向同时插值。

## 二　只用最早的 $m$ 项

取
$$
                  d=\left\lceil(g!m/D)^{1/g}\right\rceil .
$$
在阿贝尔簇上 $h^0(G,L^d)=d^g D/g!$，由 Riemann–Roch、典范丛平凡及 Kodaira 消失即可。故存在非零 $s$ 在 $J_{m-1}$ 上消失。由稠密性其真实消失阶 $M$ 有限，且 $M\ge m-1$。应用 (2) 再限制到 $J_m$，得
$$
                        H^0(G,L^{2d})\twoheadrightarrow H^0(J_m,L^{2d}).
                                                                    \tag{3}
$$

对任意包含 $J_m$ 的 $Z$，(3) 经过 $Z$ 的截面空间。写 $\delta=\deg_L Z$，则
$$
                  m\le h^0(Z,L^{2d})\le \delta\binom{2d+k}{k}.       \tag{4}
$$
为核对右界，可拉到 $Z$ 的射影解消，此时 $L$ 的拉回仍无基点。逐次取一般超平面截面，所得各层光滑，允许不连通。任何一层的各个分量都遇解消同构的开部，因为其补集维数较低，一般超平面逐次使它降维或避开。故各分量顶次数为正，分量数至多 $\delta$。每层零次扭转的截面数因此至多 $\delta$，末层在每一次扭转的截面数等于 $\delta$。逐次用超平面正合列和 Pascal 公式得对任意 $l\ge0$ 都有上界 $\delta\binom{l+k}{k}$，特别得 (4)。这证明 (1) 的下界。

## 三　用一般完全交反向实现

令 $l=\max(2d+1,g+1)$。由 (3)，$L^{l-1}$ 也满到 $J_m$，只需乘一份在零点可逆的截面。因此
$$
                 H^i(G,\mathcal I_{J_m}L^{l-i})=0
                       \qquad (1\le i\le g).
$$
$i=1$ 用刚才的满射及正次幂消失，$i>1$ 用零维支撑和 $l-i>0$。按 [Castelnuovo–Mumford 正则性](https://stacks.math.columbia.edu/tag/089X)，将该理想层沿 $L$ 的嵌入推到射影空间，即知 $\mathcal I_{J_m}L^l$ 全局生成。

取 $g-k$ 枚一般截面。零点以外由 Bertini 同时光滑横截。零点的完成局部坐标可取为 $z_1,\ldots,z_g$，令弧为 $z_1=t,\ z_j=0$ 对 $j>1$。于是 $J_m$ 的理想为 $(z_1^m,z_2,\ldots,z_g)$，其一次部分维数 $g-1$，全局生成保证可选 $g-k\le g-1$ 个独立一次部分。故所取截面在零点亦横截。所得 $Z$ 光滑纯维数 $k$，连通性由 [VIII 第三节](./elliptic-VIII.zh.md) 同样的 Koszul 与负扭消失得到。其次数为 $D l^{g-k}$，这证明上界。光滑性给 $J_m$ 向 $Z$ 的形式提升。这里要求的只是保留这 $m$ 项，延拓后的高次可改变。
