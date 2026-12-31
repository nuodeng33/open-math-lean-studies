# 对截面中的除子，实际延拓界可统一多乘整个厚度

取光滑连通复射影 $X$，$\dim X=n\ge3$，$L$ 很丰沛，$B\in|L^d|$ 光滑。设 $m\ge2$，$Z_m\subset mB$ 是有效 Cartier 除子，其限制 $Z\subset B$ 光滑不可约，余维一。次数 $e=\deg_L Z$。

**手证。** 存在 $\delta_{X,L}>0,d_0$ 与 $B,m,Z_m$ 无关，使得
$$
 d\ge d_0,\qquad e<\delta_{X,L}m d^2
$$
时，$Z_m$ 是 $X$ 中唯一一份不可约约化除子 $W$ 与 $mB$ 的概形交。若 $n\ge4$，可取 $d_0=1$。第 37 份中 $X=\mathbb P^1\times\mathbb P^{k+1}$ 的例子给匹配的 $m d^2$ 失败级别。在 $n\ge4$ 时也允许 $m=1$，同一证明有效。

### 1　先提升线丛，特别是三维原簇

记 $M_m=\mathcal O_{mB}(Z_m)$。$n\ge4$ 时由 Lefschetz 已知 $M_1$ 唯一来自 $X$。$n=3$ 时，利用给定 $M_2$ 的过渡函数取 $d\log$，再沿 $B$ 取系数，得到一份
$$
     H^1(B,\Omega_X^1|_B)
$$
中的类，映射到 $c_1(M_1)\in H^1(B,\Omega_B^1)$。因高次时 $H^i(X,\Omega_X^1(-d))=0$ 对 $i=1,2$ 成立，此类来自 $H^1(X,\Omega_X^1)$。

整格上 $H^2(X,\mathbb Z)\to H^2(B,\mathbb Z)$ 是单射且余核无挠。事实上相对群 $H^i(X,B;\mathbb Z)$ 对偶于 $H_{6-i}(X\setminus B,\mathbb Z)$。右侧空间为光滑仿射三维簇，具有实维至多三的 CW 模型，故 $i=2$ 时为零，$i=3$ 时为自由群。由此 $c_1(M_1)$ 的整类也来自 $X$，且来源为 $(1,1)$ 型。由 Lefschetz $(1,1)$ 定理及 $\operatorname{Pic}^0(X)\simeq\operatorname{Pic}^0(B)$，得到唯一线丛 $M$ 满足 $M|_B\simeq M_1$。

在所有 $n\ge3$ 上，$H^1(B,\mathcal O_B(-jB))=0$ 对 $j\ge1$ 成立，用 Serre 对偶及 Kodaira 消失即可。故逐层限制 $\operatorname{Pic}(mB)\to\operatorname{Pic}(B)$ 单射。于是 $M|_{mB}\simeq M_m$。

### 2　只用有效性控制环境类

这里不要求 $M_1$ 全局生成。令 $h=c_1(L)$，$u=c_1(M)$。在 $N^1(X)_\mathbb R$ 取一组基 $D_i$，并选 $\eta>0$ 使所有 $h\pm\eta D_i$ 都丰沛。由 $Z$ 有效，
$$
 u h^{n-1}=\frac ed,\qquad
 \big|u D_i h^{n-2}\big|\le\frac{e}{\eta d}.
$$
第二项由 $Z$ 与 $(h\pm\eta D_i)h^{n-3}$ 的交数非负直接得到。广义 Hodge 指数定理使 $x\mapsto(xD_i h^{n-2})_i$ 为线性同构。故 $du/e$ 落在与 $Z$ 无关的固定紧集。由丰沛锥开性，存在统一 $\delta>0$ 使 $e<\delta m d^2$ 时 $md h-u$ 丰沛。

由 Serre 对偶和 Kodaira 消失，
$$
 H^0(X,M(-mB))=H^1(X,M(-mB))=0 .
$$
所以定义 $Z_m$ 的截面唯一提升到 $X$，其零除子 $W$ 具有所需的交。任一不可约分量都与丰沛 $B$ 相交，且 $B$ 自身不是分量。因截面 $Z$ 光滑不可约，$W$ 只能有一个分量且重数为一。$W$ 为 Cartier 除子，无嵌入分量，故 $W$ 整。若改变线丛同构，所差的全局单位为常数，因为 $H^0(B,\mathcal O_B(-jB))=0$。故提升的除子本身唯一。

### 3　回到任意余维时能直接用的情形

若 $Z_m$ 已位于固定光滑 $(k+2)$ 维子簇 $Y\subset X$ 的 $mB|_Y$ 中，$B|_Y$ 光滑，且 $Z_m$ 在该处为 Cartier 除子，则对 $Y$ 应用以上论证。即使超出次数界，线丛提升本身依然成立。特别当 $Y\subset X$ 是正则嵌入时，沿 $mB|_Y\hookrightarrow mB$ 推前的 $[\mathcal O_{Z_m}]$ 来自 $K_0(X)$，用两份环境线丛之差在 $Y$ 上推前、再导出限制即可。这里导出基变换成立，因为 $f$ 在 $Y$ 上为正规元。

故对于需要检验代数读数的高次截面，任意次数的横向延拓若全部落在这种固定光滑低一维余维环境内，已可无代价清除。若允许 $Y$ 随 $d$ 变化，$n_Y=3$ 时必须另核第 1 节中 $\Omega_Y^1(-d)$ 的统一消失。
