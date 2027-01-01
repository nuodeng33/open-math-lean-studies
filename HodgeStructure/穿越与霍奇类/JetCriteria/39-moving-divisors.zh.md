# 低次移动环境中的除子读数已来自原簇，次数不受限制

取 $X\subset\mathbb P^N$ 光滑，$B\subset X$ 为 $d$ 次光滑截面。设 $Y\subset X$ 是光滑连通 $(k+2)$ 维子簇，$k\ge1$，允许随 $B,d$ 改变。令
$$
 D=B|_Y,\qquad c=N-k-2.
$$
假定 $D$ 光滑，$m\ge2$，给定 $Z_m\subset mD$ 为有效 Cartier 除子。若 $k=1$，再要求当 $c>0$ 时 $Y$ 在 $\mathbb P^N$ 中可由次数至多 $a$ 的方程概形论切出，$d>(c+2)a$。若 $k\ge2$，无需这个条件。

**结论。** $[\mathcal O_{Z_m}]$ 在 $K_0(mB)$ 中来自 $K_0(X)$ 的整类。结论不限制 $Z_m$ 的次数，不要求某个具体截面可以延拓。

## 1　小方程控制全部正次数的微分消失

以下验证一个稍一般的事实。设 $Y\subset\mathbb P^N$ 光滑、余维 $c>0$，由次数不超过 $a$ 的方程概形切出。则
$$
      H^i(Y,\Omega_Y^r(t))=0 \qquad
       (i>0,\ 0\le r\le\dim Y,\ t>(c+r)a).
 \tag{1}
$$

记理想层为 $I$，余法丛为 $E=I/I^2$。由 [Bertram–Ein–Lazarsfeld，命题 1](https://www.math.stonybrook.edu/~roblaz/Reprints/Bertram.Ein.Laz.VTE.pdf#page=1)，对 $b>0$，$H^i(\mathbb P^N,I^b(u))=0$ 当 $i>0,\ u\ge(c+b-1)a-N$。由正则嵌入，$I^j/I^{j+1}=\operatorname{Sym}^j E$。用商正合列得
$$
 H^i(Y,\operatorname{Sym}^j E(u))=0\qquad (i>0,\ u\ge(c+j)a-N).
 \tag{2}
$$
$j=0$ 时还用 $\mathcal O_{\mathbb P^N}(u)$ 在 $u\ge-N$ 的高次消失。

对 $0\le b\le N$，由
$\Omega_{\mathbb P^N}^b=\bigwedge^{N-b}T_{\mathbb P^N}(-N-1)$
及 Euler 正合列，得到一份有限局部自由分辨，第 $\ell$ 项是若干
$\mathcal O(-b-1-\ell)$，$0\le\ell\le N-b$。这里第零项满射到目标，来自线丛子丛商的外幂分辨。限制到 $Y$ 并张量 $\operatorname{Sym}^j E(t)$，所有扭转至少 $t-N-1$，故由 (2) 得
$$
 H^i(Y,\operatorname{Sym}^j E\otimes\Omega_{\mathbb P^N}^b|_Y(t))=0
 \quad(i>0,\ t>(c+j)a).
$$
再取余法丛正合列的外幂分辨，$\Omega_Y^r(t)$ 的第 $j$ 项正是上式 $b=r-j$ 的层。由这些项的高次消失得到 (1)。

## 2　提升除子类并推前

若 $\dim Y=3$，取 $r=2$ 并用 Serre 对偶，得到
$$
      H^1(Y,\Omega_Y^1(-d))=H^2(Y,\Omega_Y^1(-d))=0.
$$
$c=0$ 时在射影空间直接用 Euler 正合列。于是[第 38 份第 1 节](./38-divisors.zh.md)对这个移动 $Y$ 适用。若 $\dim Y\ge4$，直接用 Picard 的 Lefschetz 同构。均得 $\mathcal O_{mD}(Z_m)\simeq M|_{mD}$，$M\in\operatorname{Pic}(Y)$。

令 $i:Y\to X$。在 $Y$ 上 $f$ 为非零因子，所以
$$
 [\mathcal O_{Z_m}]=
   L\mathrm{res}_{mB}\big(i_*([\mathcal O_Y]-[M^{-1}])\big).
$$
$X$ 光滑，右侧在 $X$ 上有有限局部自由分辨，限制时由非零因子条件无多余 Tor。这给出所需的实际整虚类。

## 3　一次加厚时的直接判定

若 $Z\subset B$ 光滑、维数 $k$，已给出横向加厚 $Z_2\subset2B$，仅需找到 $Y$ 包含约化的 $Z$，且 $D$ 光滑并有如上次数条件，同时确保 $I_Y$ 的生成次数小于 $d$。事实上每个生成方程都在 $Z_2$ 上为零，因为多出的核是 $\mathcal O_Z(-d)$。故 $Z_2\subset2D$。在 $Y$ 上，$Z\subset D$ 为光滑余维一，取其局部方程 $g_0$，可提升为 $2D$ 中在 $Z_2$ 上消失的 $g$。这是因为 $f$ 在 $Z_2$ 上生成 $\mathcal O_Z(-d)$，可以减去一份 $f$ 的局部倍数。该 $g$ 正规，且给出的两倍截面限制核和 $Z_2$ 相同，由短正合列比较即知 $Z_2$ 为 $2D$ 中 Cartier 除子。因此第 2 节适用。

本论证的局限是低次方程共同容纳 $Z$ 时，包容簇及其截面可能奇异。不能把只在 $Z$ 一般点光滑直接代入。
