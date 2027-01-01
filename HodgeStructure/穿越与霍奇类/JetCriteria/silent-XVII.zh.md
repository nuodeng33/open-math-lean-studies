# 任意有限段绝对微分的像，恰是同一张单支曲线上的整 K 读数

**工作手证，待独审。** 取 $k=\overline{\mathbb Q}$，$X$ 光滑连通复射影。沿主册 W1380，记
$$
 I^w_{a,b}
   =\operatorname{im}\left[
       \mathbb H^w(X,\Omega^{[a,b]}_{X/k})\longrightarrow
       \mathbb H^w(X,\Omega^{[a,b]}_{X/\mathbb C})\right],
                  \qquad 0\le a\le b .
$$
按复数底 Hodge 退化，将这个像置于 $H^w_{\rm dR}(X/\mathbb C)/F^{b+1}$ 中。它一般只对 $k$ 线性。本页所有参数曲线和指定投影都可取在 $k$ 上。初始的 $X$ 不作这一要求。

**定理。** 对每个 $\ell\ge1$ 可预选一张约化射影有理曲线 $C/k$，正规化 $\pi:\mathbf P^1\to C$ 为同胚，只有一个单支奇点，再选一枚 $k$ 线性映射
$$
                           \chi:H^1(C,\mathcal O_C)\to k .
$$
对**所有** $X,w$ 和 $b-a+1=\ell$，下述读数的像恰为 $I^w_{a,b}$，无需再取有理或复线性张成。置 $i=2b-w$，读数定义在整群
$$
       \ker\big[K_i(X\times_k C)\to K_i(X\times_k\mathbf P^1)\big].
                                                                    \tag{1}
$$
这里取完美复形的非连通 $K$ 群。只关心 $w\le2b$ 时不用负次群。下页对后一个范围还将同一结论转为实际 $K_0$ 整类。

## 一　精确停在某一级的参数

对 $k$ 上的参数记
$$
 D(Z)=R\Gamma(Z,\widehat{\mathrm{dR}}_{Z/k}),\qquad
 M_j(C)=\operatorname{im}\big[H^1(D(C)/F^j)\to H^1(\mathcal O_C)\big],
$$
$$
 R_j=\operatorname{fib}\big[D(C)/F^j\to D(\mathbf P^1)/F^j\big].
$$
有 $H^1(R_1)=H^1(\mathcal O_C)$，而 $H^1(R_j)$ 在其中的像是 $M_j$，由正规化的零次常数可提升及截断一次上同调消失即得。

取
$$
          \eta\in M_\ell(C)\setminus M_{\ell+1}(C),\qquad
        \chi(\eta)=1,\quad \chi(M_{\ell+1}(C))=0.
                                                                    \tag{2}
$$
$\ell=1$ 可取主册 W1371 的普通尖点三次曲线，因 $d\partial(s)\ne0$，已有 $M_2=0$。$\ell\ge2$ 用 [silent-XV](./silent-XV.zh.md) 中 $a=\ell$ 的曲线。该曲线和差函数由整幂、整数系数多项式与常数项为一的有限次截断平方根给出，故都有 $k$ 模型。截断的像与扩域相容，由有限份形式分次上的导出外幂及平坦换底即知。由此 (2) 在 $k$ 上成立，$\chi$ 也可在 $k$ 上作线性选取。后文不需要 $\eta$ 的全段提升，只取 $R_\ell$ 中一份一次原像。

## 二　整个相对不变量都与平凡化无关

主册 W1382 在半正规化上整零的情形研究完整相对负循环的一阶抽取。在本页所选的单支参数上可在整谱长正合列中直接解决任意次数。对任意辅助 $Z$，取 $C$ 的一枚光滑 $k$ 点 $q$。其 $\mathcal O_C(-q)$ 在正规化上就是 $\mathcal O_{\mathbf P^1}(-1)$。按射影丛公式，$1,\mathcal O(-1)$ 与 $K_{i+1}(Z)$ 的外乘已给满全部 $K_{i+1}(Z\times\mathbf P^1)$。因此
$$
             K_{i+1}(Z\times C)\longrightarrow
                              K_{i+1}(Z\times\mathbf P^1)
$$
对每个 $i$ 整满。射影丛公式的非连通版本可由 $\mathbf P^1_Z$ 的两项对角消解及两个外积函子给出的半正交分解，配合 $K$ 的可加性得到。由此同伦纤维的 $\pi_i$ 就是 (1) 的核（以 $Z$ 代 $X$）。在取陈特征以前，平凡化的全部歧义已经消去。此结论亦适用于 $Z=X\times_k E^h$，$E$ 为下页所用的椭圆曲线。

另一方面，按 [CHSW，推论 3.13、定理 4.5–4.6](https://arxiv.org/pdf/math/0502255#page=13)，在 $Z$ 为有限型复概形时，$K^{\rm inf}$ 与 $HP$ 沿此映射均不变。这里循环先以 $\mathbb Q$ 为底，有限型概形的底域取 $\mathbb C$。具体的抽象吹起方块只须比较一枚奇点与其正规化原像，后者约化为同一枚点。乘积后仍是同一情形。故带下标 $\mathrm{rel}$ 的同伦纤维有
$$
         K_i^{\rm rel}\xrightarrow[\sim]{\,{\rm ch}^-\,} HN_i^{\rm rel}
                     \xleftarrow[\sim]{\,\partial\,}HC_{i-1}^{\rm rel}.
                                                                    \tag{3}
$$
右侧用混合复形周期三角。$k/\mathbb Q$ 为可分代数扩张，改用 $k$ 底不变，可先在有限可分扩张上用余切复形及 Hochschild 比较，再取并。有限段的导出 Hodge 分解也足以完成下述抽取。

## 三　提取和必要性

写 $P_X=R\Gamma(X,\Omega^\bullet_{X/k})$，$R=\operatorname{fib}(D(C)\to D(\mathbf P^1))$ 带逐级所取的滤过，故 $R/F^j=R_j$。只使用有限截断。由 (3) 取普通循环权 $b$ 的投影，其值恰在
$$
 H^{2b-(i-1)}\left((P_X\otimes_k R)/F^{b+1}\right)
       =H^{w+1}\left((P_X\otimes_k R)/F^{b+1}\right),                \tag{4}
$$
其中张量用累加滤过。按导出 HKR，权 $b$ 的普通循环就是至多 $b$ 次形式的总复形移位 $2b$，在特征零下为自然直和项。可由分次混合复形取权及 [Bals 的比较](https://arxiv.org/abs/2301.03112) 验证。具体对仿射图用半自由代数分辨，普通循环采用非负多项式方向，固定权只保留有限多项，正是所写截断。沿参数和原簇取积，两个分辨的外张量算总形式，先按总次数截断再取有限覆盖的 Čech 比较即可。$X/k$ 未必有限型，但每个光滑仿射片为有限型光滑 $k$ 代数的滤过余极限，故其导出形式可用普通形式复形。这一段不要求全完成与无限直和交换。

将 (4) 投向 $(P_X/F^{b+1})\otimes R_1$，取 Künneth 中两份次数 $w,1$，再按 (2) 作 $\chi$ 收缩。所得在 $H^w(P_X/F^{b+1})$。最后将 $X/k$ 微分投至 $X/\mathbb C$，即定义此次读数。

在转到复数底之前，该向量模去 $F^a$ 已为零。因为相应复合可以先走
$$
               (P_X/F^a)\otimes R_{\ell+1}.
$$
确实第一份最高次数 $a-1$，第二份最高次数 $\ell$，之和正好 $b$，所以这一路投影有定义。其第二份的一次上同调转至 $R_1$ 的像被 $\chi$ 杀掉。因此由短正合三角，收缩结果来自
$$
                    H^w(F^a P_X/F^{b+1}P_X).
$$
当 $a=0$ 时第一份目标本来就是零。转到复数底即给所求必要性。这里是在整个复形上取合法矩形投影，并没有对 $X/k$ 假设 Hodge 退化。

## 四　充分性

给定有限段的一份绝对原像，外乘 (2) 中 $\eta$ 在 $H^1(R_\ell)$ 的一份提升。由于 $a+\ell=b+1$，两份可以先作
$$
        (F^a P_X/F^{b+1}P_X)\otimes R_\ell
                      \longrightarrow (P_X\otimes R)/F^{b+1}.
$$
改变任一截断代表均在右侧变成零，故给 (4) 的一份类。再按 (3) 反向取一份真正的整类。由 $\chi(\eta)=1$，读数恰为原向量，统一的连接号可取输入的相反数校准。

也可在读数时先取复底的相对负循环类。周期比较仍为零，因正规化为射影同胚，Bhatt 的完成比较后用 Hartshorne 代数 de Rham 和贝蒂比较即可。由 (3) 的自然性，在复底走相同的权 $b$ 抽取和 $\chi_\mathbb C$ 投影，等同于最后才将 $P_X$ 投至复底。故不必先取得一个未指定的绝对提升再为读数附加选择。相对类本身已经从 (1) 唯一确定。
