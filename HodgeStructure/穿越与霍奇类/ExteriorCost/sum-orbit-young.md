# 任意杨子群的全部子轨道长度，共同分母对轨道大小至多为固定次幂

令 $a_1\ge \cdots\ge a_t\ge 1$，$m=\sum_i a_i$，在 $S_m$ 的有序分块集
$$
            X=S_m/H,\qquad H=\prod_i S_{a_i},\qquad
                    n=|X|=\frac{m!}{\prod_i a_i!}
$$
上取 [147](./sum-orbit-anchor.md) 的 $\Delta(X)$。以下证明存在**绝对**常数 $C$，不问块数与块长，均有
$$
                               \Delta(X)\le n^C.
$$
只估每份单独的子轨道长度是不够的，因为至少要同时清除同一张表的全部分母。

## 一　先拿掉最大块与自身的交

两份有序分块按交集大小给出一个非负整数阵 $b_{ij}$，行和列和都给列 $(a_i)$。第一份分块的逐块稳定子在第二份上的轨道长度为
$$
                     \prod_i\frac{a_i!}{\prod_j b_{ij}!}.
$$
若 $t=1$，显然成立。以下取 $r=m-a_1>0$，$s=a_1-b_{11}\le r$。先从上式取出 $\binom{a_1}s$。令 $u=\min(r,a_1)$，则
$$
                \binom{a_1}s\ \big|\ \binom{a_1}u\binom us .
$$

$\binom{a_1}u\le\binom mr\le n$，而各 $\binom us$ 的最小公倍数整除 $\operatorname{lcm}(1,\ldots,u)$。后者用 Legendre 公式逐素数幂看，每层的进位只有零或一。以后均用
$$
            \Psi(x)=\sum_{\ell^j\le x}\log\ell=O(x)
$$
其中 $\ell$ 遍素数，$j\ge1$。确实 $\Psi(2m)-\Psi(m)\le\log\binom{2m}{m}$，逐次对二幂求和即可。所以这一项的共同对数代价为 $\log n+O(r)$。

## 二　按每个素数幂另选大块

剩下的多项式系数是删去 $b_{11}$ 的表逐行取多项系数再相乘。新行、列和同为 $(s,a_2,\ldots,a_t)$，总质量 $s+r\le 2r$，第一行、第一列的原交格置零。给定素数幂 $q=\ell^j$。在 Legendre 公式中，这一层的贡献等于
$$
              \sum_i\left\lfloor\frac{\sum_j b'_{ij}}q\right\rfloor
                   -\sum_{ij}\left\lfloor\frac{b'_{ij}}q\right\rfloor .
$$
若 $q>r$ 逐行已为零。以下假设 $q\le r$。

第一块总当作大块。其它第 $i$ 块在 $a_i\ge\sqrt{rq}$ 时取为大块，置
$$
                 H(q)=\#\{i>1:a_i\ge\sqrt{rq}\}.
$$

第一项去下取整，第二项只保留大块之间的交，再将每格的下取整误差计一。没计的质量至多是小行和小列的总质量之和。故上式至多为
$$
                  (1+H(q))^2
                      +\frac2q\sum_{i>1,\ a_i<\sqrt{rq}} a_i .
$$
重要的是此界不依赖任何 $b_{ij}$，也不依赖 $s$。所以可直接按此上界估全部表的最小公倍数。

按素数幂乘 $\log\ell$ 求和。第一项连同常数部分是 $O(r)$，因为
$$
     \sum_{q\le r} H(q)^2\log\ell
       =\sum_{i,j>1} \Psi\left(\frac{\min(a_i,a_j)^2}{r}\right)
       \ll \frac1r\sum_{i,j>1}a_i a_j=r.
$$
对第二项，固定 $i>1$，只用 $a_i^2/r<q\le r$。按二进区间分组并用 $\Psi(x)=O(x)$，得
$$
            \sum_{a_i^2/r<q\le r}\frac{\log\ell}q
                        \ll 1+\log(r/a_i).
$$
合计对数代价为
$$
                       O\left(r+\sum_{i>1} a_i\log(r/a_i)\right).    \tag{1}
$$

## 三　与原轨道比较

把各块依大小顺次加入，加入第 $i>1$ 块时的二项系数至少 $\binom{2a_i}{a_i}\ge2^{a_i}$，所以 $r\le\log_2 n$。而
$$
       \log n\ \ge\ \log\frac{r!}{\prod_{i>1}a_i!}
                    \ \ge\ \sum_{i>1} a_i\log(r/a_i)-r .
$$
故 (1) 及第一节的代价之和至多为 $O(\log n)$，证毕。

**两个小变形。** 若先把 $H$ 换成其中任一指数至多二的 $H'$，则新子轨道长度均整除 $2\Delta(X)$。事实上 $H$ 在双盖上每条轨道长是下方轨道长的一倍或二倍，换作 $H'$ 以后每条子轨道又整除这份长度，因为 $H'$ 正规。若在 $X$ 或在这份双盖上改以 $A_m$ 作用，取任一传递分量，每点稳定子也是原稳定子的正规子群且指数至多二，所以子轨道长度仍整除原值。
