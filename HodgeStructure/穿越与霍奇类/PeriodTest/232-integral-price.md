# 232　无迹的两槽整下降恰失去哪些分母，每个亏格都有取等实物

**工作手证，待独立复核。** 按 [第 231 份](./231-integral-slant.md) 用整群 $H=H^a(X,\mathbb Z)$，$H_c=N_\mathbb Z^c H$。令 $K_2\subset V^{\otimes 2}$ 为一次张量中交型收缩
$$
                \kappa: V\otimes V\longrightarrow\mathbb Z
$$
的核。取与该约定相容的符号，令 $\omega=\sum_{i=1}^g(e_i\otimes f_i-f_i\otimes e_i)$，于是 $\kappa(\omega)=2g$。有自然同构
$$
 \boxed{\
 \frac{N_\mathbb Z^c H^{a+2}(X\times C^2)
                    \cap(H\otimes K_2)}
       { H_c\otimes K_2}
      \ \simeq\ (H_{c-1}/H_c)[2g] .\ }                          \tag{1}
$$
右方表示被 $2g$ 杀掉的子群。

的确，第 231 份给出每份这样的输入模 $H_c\otimes V^{\otimes2}$ 恰为 $\bar z\otimes\omega$，其中 $\bar z\in H_{c-1}/H_c$。由于 $\omega$ 有整系数一，$\bar z$ 唯一。无迹性给 $2g\bar z=0$。若 $\bar z=0$，因 $\kappa$ 在整群上有截面 $1\mapsto e_1\otimes f_1$，$x$ 已在 $H_c\otimes K_2$，即使 $H$ 有挠也成立。反向若 $2g\bar z=0$，取任一代表 $z\in H_{c-1}$，则
$$
                  z\otimes(\omega-2g\,e_1\otimes f_1)                 \tag{2}
$$
由第 231 份正好属于分子，像为 $\bar z$。

## 每个正亏格 $g$ 的下界

取 $m=2g$。可在 $\overline{\mathbb Q}$ 上取得一张 $\mathbb P^4$ 中光滑三维超曲面 $X$，它上面每条曲线的次数都被 $m$ 整除。具体用 [Totaro，引理 3.1](https://www.math.ucla.edu/~totaro/papers/public_html/integral.pdf#page=4)，在足够大素特征上取
$$
              Y=\mathbb P^3,\qquad L=\mathcal O(6m),\qquad
              k=6m,\qquad d=(6m)^3 .
$$
素数取大于 $d$。所有曲线的 $L$ 次数均被 $k$ 整除，引理给出的光滑 $d$ 次超曲面上每条曲线的次数乘六均被 $k$ 整除。换到复数域后同样成立，因为每个指定 Hilbert 多项式的非空射影 Hilbert 概形若有复点也有代数数点，次数可按一维循环分解。这里只需存在一张，未声称次数最小。$g=1$ 时也可直接取该文推论 3.2 的六十四次例子。

现在取 $a=4,c=2$。整弱 Lefschetz 与对偶给
$$
         H^4(X,\mathbb Z)=\mathbb Z u,\qquad \int_X h u=1,
           \qquad h^2=d\,u .
$$
设全部曲线次数的最大公因数为 $D$。$m\mid D$ 且 $D\mid d$。由支撑对偶，$H_2=D\mathbb Z u$，因为余维二闭集的顶维整同调恰由各曲线基本类生成。另有 $H_1=H$。这里下标指余级而非同调次数，理由是取一张光滑超平面截面 $S$，整弱 Lefschetz 在同调边界次数给 $H_2(S,\mathbb Z)\to H_2(X,\mathbb Z)$ 满射，对偶后就是 $H^2(S,\mathbb Z)\to H^4(X,\mathbb Z)$ 的 Gysin 满射。

取 $z=(D/m)u$。这是整霍奇类，在 $H_1/H_2$ 中阶恰为 $m$。于是 (2) 给出 (1) 左方阶恰 $2g$ 的元素。原簇的系数确实要乘 $2g$ 才普遍能按原余级下降，而非正交分解时人为引入的分母。此处 $D$ 只用于选取达到该阶的元素，不需已知其数值。

这个例子用到整霍奇猜想的已知失败。$z$ 在有理系数下由 $h^2$ 张成，(2) 中的曲线张量也未要求为霍奇向量。它不否定一般有理霍奇猜想。
