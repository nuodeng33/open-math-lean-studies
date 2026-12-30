# 一个秩一算子在互不交块上的和，核维数不依赖漏掉哪一类

用[第一份](./01-threshold.md)中的 $N,T,W,r,t$。取 $X^d$ 上一点的顶类 $u$，$\int u=1$。令 $D=\langle u,\xi\rangle_\mathbb Q$。这是两个平凡圆周模的直和，$N(u)=\xi$，$N(\xi)=0$。

选一个有理的、保持 Hodge 圆作用的直和分解
$$
                       W^{\otimes d}=D\oplus B,\qquad B\subseteq\ker N .
$$
具体地，取 $\eta\in H_d$ 与 $\xi$ 配对为一。用 $\eta-\langle u,\eta\rangle 1$ 替换 $\eta$，仍与 $\xi$ 配对为一而垂直于 $u$。令 $B$ 为积分与配 $\eta$ 这两份有理泛函的公共核。这不涉及任何代数投影假设。

## 1　按平凡二元块的个数分开

记 $c_a$ 为 $B^{\otimes a}\otimes W^{\otimes t}$ 的有理 Hodge 圆不变量维数。对每个 $0\le m\le r$ 有
$$
             h_{dm+t}=\sum_{j=0}^m\binom mj 2^j c_{m-j}.
 \tag{1}
$$
在固定 $j$ 份 $D$ 的直和项中，因为 $D$ 的有理基被逐点固定，不变量空间恰为 $D^{\otimes j}$ 张量其余块的不变量空间，$T$ 只在这 $j$ 个二元因子上作用。

把 $D$ 识别成 $\mathfrak{sl}_2$ 的标准二维模，使 $N$ 是一枚标准升算子。只是在 $D$ 上引入这个辅助作用，不要求它来源于几何。$T$ 的限制是张量表示的升算子。每份不可约 $\operatorname{Sym}^mD$ 提供一维核；当 $m$ 偶时有一个零权，$m$ 奇时有一个一权。因此标准 $j$ 次张量上的核维数为
$$
      B_j=\binom{j}{\lfloor j/2\rfloor}.
$$
这也可用二维 Clebsch–Gordan 分解和直接数权得到。由此
$$
             \dim\ker(T|_{H_n})=
                    \sum_{j=0}^r\binom rj B_j c_{r-j}.
 \tag{2}
$$

## 2　消去未知的分块维数

令 $P(z)=\sum_{j=0}^r\binom rj z^j c_{r-j}$。由 (1) 及二项式展开，
$$
               P(z)=\sum_{j=0}^r\binom rj (z-2)^j h_{n-dj}.
$$
用 $[w^0]$ 取 Laurent 常数项。因 $[w^0]\,(1+w)(w+w^{-1})^j=B_j$，(2) 等于 $[w^0]\,(1+w)P(w+w^{-1})$。另一方面，
$$
  [w^0]\,(1+w)(w+w^{-1}-2)^j
   =[w^j]\,(1+w)(w-1)^{2j}
   =(-1)^j\left(\binom{2j}j-\binom{2j}{j-1}\right).
$$
括号为第 $j$ 个 Catalan 数，$j=0$ 时按一计算。这就给了[有限检验的公式 (2)](./01-threshold.md)。整个核维数只依赖这些幂的 Hodge 维数，在缺失类的具体选取之前已经确定。

若 $H_d$ 仅有一维，则低次结论本来就成立；核公式只需用于假设存在非零漏检方向的情形。正维时单位和点类已经线性无关。
