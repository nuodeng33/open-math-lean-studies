# 442　双盖反号体积的实际来源。先把每对分歧点的留数配成相反数

取任意光滑连通复射影曲线 $Y$，属 $g\ge1$，双盖 $p:C\to Y$，分歧除子
$$
                      B=b_1+\cdots+b_{2e},\qquad e\ge1
$$
约化。$p$ 的反演为 $\iota$，分歧点的原像为 $r_j$。置
$$
     m=g-1+e,\qquad n=2m,\qquad
          p_*\mathcal O_C=\mathcal O_Y\oplus L^{-1},\quad
                      F\in H^0(Y,L^2),\quad (F)_0=B .
$$
则 $g(C)=2g-1+e$，$H^1(C)^-$ 维数为 $n$。

本组直接在 $C^n$ 上构造一对对称的有效整数循环 $Z_+,Z_-$，均维数 $m$。它们满足
$$
   p(c_1)+\cdots+p(c_n)\sim K_Y+B
              \quad\text{在每枚所用点组上},                           \tag{1}
$$
且任意一个位置的反演都交换这两份。下一页将证明差循环实现全部反号一次上同调的顶外幂，并计算映到 Prym 平移簇上的实际次数。若 $Y$ 到椭圆曲线有单分歧映射，还能使循环的支撑恰在一份指定和值纤维内，逐个读出临界点的取向。

## 一　留数线性系

任取 $B$ 的分对，写为 $(b_{2j-1},b_{2j})$。在 $|K_Y+B|$ 中取线性子系 $\Lambda$，要求
$$
      \operatorname{Res}_{b_{2j-1}}(\sigma)
           +\operatorname{Res}_{b_{2j}}(\sigma)=0
                                   \qquad(1\le j\le e).
$$
$\sigma$ 作为亚纯一次式时至多在 $B$ 有单极，作截面时它的零除子记为 $D_\sigma$，即把亚纯一次式的除子加上 $B$。总留数映射给满和零表，因核为 $H^0(K_Y)$，而 $h^0(K_Y+B)=g-1+2e$。所以 $\dim\Lambda=m$，各对的第一枚留数 $a_j$ 在未射影化的空间中独立。

$\Lambda$ 无基点。$B$ 外可用全纯微分，$B$ 上可用指定留数。故一般 $D_\sigma$ 为不碰 $B$ 的 $n$ 枚不同点。在对称积 $C^{(n)}$ 上取 $p^{(n)}$ 对 $\Lambda$ 的原像，按一般位置取回。该映射有限，在互异又避开分歧的开部上平展。下文在此开部取两份开闭子集，再分别在 $C^{(n)}$ 及全有序 $C^n$ 中取约化闭包。每个分量均为 $m$ 维。

## 二　一次真正的开根

取 $L$ 的有理截面 $t$，令 $T=\operatorname{div}t$，避开 $B$。在 $Y$ 上记 $f=F/t^2$，在 $C$ 上记 $w$ 为相应根。则
$$
                  \operatorname{div} f=B-2T,\qquad
                  \operatorname{div} w=\sum_j r_j-p^*T .
$$
对一般的 $D_\sigma$ 有
$$
        \prod_{b\in D_\sigma} f(b)
          = c\left(\frac{\prod_{j=1}^e a_j}
                             {\prod_{t_0\in T}\sigma(t_0)^{v_{t_0}T}}\right)^2
          =:\mathcal R(\sigma)^2 .                                   \tag{2}
$$
式中各固定位置取定标架，$c$ 非零常数；取定它的一枚平方根来定义 $\mathcal R$。分子与分母同为齐次次数 $e$，允许 $T$ 带负重数。式子可由 [Weil 互反](https://www.math.wustl.edu/~matkerr/Reciprocity.pdf#page=4) 立得，直接比较除子也够用。对无基点线性系，在它的万能零除子上将 $f$ 取有限范数。对任一固定 $y$，经过 $y$ 的零除子给一份超平面，重数一，因为万能零除子在 $Y$ 上是射影丛，其上 $y$ 的逆像同构到该超平面。于是范数的除子恰是按 $\operatorname{div}f$ 各重数取的超平面之和。每对 $b$ 的超平面相同，给出平方。两函数在射影参数空间同除子，比例为常数。

在 $C^{(n)}$ 的原像中按
$$
                      \prod_{i=1}^n w(c_i)=\pm\mathcal R(\sigma),
                   \qquad \sum p(c_i)=D_\sigma                         \tag{3}
$$
分开，记相应闭包为 $Z_\pm^{\rm sym}$，全有序的为 $Z_\pm$。此处先避开 $T$ 及 $B$。每个一般 $D_\sigma$ 有 $2^{n-1}$ 份无序提升取各号。式 (3) 对重排完全不变，而对任一位置翻号交换，故在取整闭包后仍有这些相容性。这样的平方根由线性系的所有点一并给出，未对不同槽私选不相容的局部符号。
