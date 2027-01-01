# 把一份法向导子化成真正的三次零箭头

工作手证。取光滑复射影 $X$，$Y\subset X$ 为约化纯余维 $p\ge1$ 的子簇。设 $\pi:\widetilde Y\to Y$ 是有限正规化，$S\subset\widetilde Y$ 为有效 Cartier 除子，$\mathcal I=\mathcal O_{\widetilde Y}(-S)$。给定
$$
        f\in H^0(\widetilde Y,\mathcal O_{\widetilde Y}(S)),
$$
视为在每个分量上的有理函数，允许沿 $S$ 有极点。假设有一枚 $\mathcal O_Y$ 线性映射
$$
 \theta:\pi_*\mathcal O_{\widetilde Y}\longrightarrow\pi_*\mathcal O_S,
 \qquad \theta(y)=fy\bmod\mathcal I\quad(y\in\pi_*\mathcal I).            \tag{1}
$$

**结论。** 有一份 $X[t]/t^2$ 上的有限投射维数相干层 $J$ 和真实箭头 $U$，满足
$$
                   \mathcal I_Y J=0,\qquad U^3=0 .
$$
其 [165 的带支撑读数](./165-koszul-moments.md) 在 $t$ 一次项沿每个分量的泛点等于该分量的基本类乘 $f$。沿法向没有更深的分母。该读数在原簇上也可由一份实际双数丛及三次零箭头给出，在 $X\setminus Y$ 上处处全为长三块。这里不保证忘掉支撑后仍非零，也不保证为贝蒂有理。

## 一　线性条件直接给出相干层

以下正规化上的各个式子都先沿 $\pi$ 推到 $Y$。取
$$
   J=\{(x,y)+t(u,v):\
        x,u,v\in\mathcal O_{\widetilde Y},\ y\in\mathcal I,\
                                      v|_S=\theta(x)\}.
$$
这是 $\pi_*(\mathcal O_{\widetilde Y}^{\oplus2}[t]/t^2)$ 内的相干 $\mathcal O_Y[t]/t^2$ 子模。乘 $t$ 后得到 $t(x,y)$，仍符合条件。按 $(x,y)$ 映到 $\pi_*(\mathcal O_{\widetilde Y}\oplus\mathcal I)$ 为满射，因为 $\pi$ 有限，$v$ 可在局部提升。核等于 $tJ=\ker t$，所以 $J$ 平坦于双数底。

把它沿闭浸入推到 $X[t]/t^2$。其投射维数局部有限，因双数底平坦，模 $t$ 后是光滑 $X$ 上相干层。具体用有限自由模逐个满射，每个核仍双数底平坦。做满 $\dim X$ 步后末核约化局部自由，由局部平坦判据或提起基与 Nakayama 即得双数层局部自由。

在 $J$ 上定义
$$
        U\big((x,y)+t(u,v)\big)=(y,0)+t(v,fy).
$$
因 $y\in\mathcal I$，故 $fy$ 正则且 $(fy)|_S=\theta(y)$，所给式子确实保 $J$。它与乘 $t$ 交换，又是 $\mathcal O_Y$ 线性的。第二次作用得到 $t(fy,0)$，第三次恒零。

在每个泛点，$S$ 条件消失，箭头写成
$$
                          \begin{pmatrix}0&1\\0&tf\end{pmatrix}.
$$
于是迹为 $tf$，正次法向矩全零。由 165–166 即得带支撑的陈特征首项。最后按 [162 第三节](./162-fixed-support.md)，用 $\mathcal O_{X_2}[u]/u^3$ 的自由负扭项消解到末核，按需改算子符号，便给出实际丛与所述补集满长性。这里 $Y$ 本身不必为正则闭浸入，因为已经直接构造了所需的有限投射维数相干层。

## 二　何时自动有 (1)

设 $\widetilde Y$ 在 $S$ 邻域光滑，$S$ 光滑。$f$ 在 $\mathcal O(S)|_S=N_{S/\widetilde Y}$ 上给一份法向截面 $\bar f$，即把 $y$ 的一阶项送到 $fy\bmod\mathcal I$ 的泛函。若它能提升为
$$
     v\in H^0(S,T_{\widetilde Y}|_S),\qquad d(\iota\pi)(v)=0
$$
其中 $\iota:Y\hookrightarrow X$，就取
$$
                         \theta(x)=dx(v)|_S .
$$
因为 $v$ 对每一份从 $Y$ 来的局部函数都给零导数，乘积求导使 $\theta$ 具有 $\mathcal O_Y$ 线性，第一阶正规对偶公式给出 (1)。特别当 $d(\iota\pi)$ 的核沿 $S$ 是直线子丛，且与 $T_S$ 横截时，该核同构于法线丛，所有 $f$ 都适用。

例如取有理尖点三次曲线，正规化为 $\mathbf P^1$，$s$ 为在尖点上方单零且在另一点单极的坐标。局部归一化映射为 $s\mapsto(s^2,s^3)$，故 $S=(s=0)$ 与 $f=1/s$ 满足条件。所得层在未修改的原簇上已是全局层，无需把参数 $s$ 误当作尖点上的一份正则函数。若沿另一光滑射影因子取外积并仍令 $f$ 从此曲线拉回，也有同一构造。

结合 [167 的极点界](./167-seminormal-support.md)，若所有非半正规余维一支的导子指数都为二，且这些支在正规化上的闭包组成满足上述横截条件的光滑除子 $S$，则这份构造已经得到全部允许分子。确实 167 迫使所有极点至多为简单极点且仅能落在 $S$，反向本页把每个这样的全局函数都取到。分子的整个空间遂为 $H^0(\widetilde Y,\mathcal O(S))$，忘支撑后仍须另算其到 $H^p(X,\Omega_X^p)$ 的像。
