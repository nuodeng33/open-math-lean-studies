# 189　两项负扭转消失，排除任意重数的无分歧运动

设 X 为光滑射影簇，维数 $D>c$，$c\ge3$，满足 $H^1(X,\mathcal O_X)=0$。L 丰沛，任意负幂在次数低于 D 均无上同调。取纯余维 c 的闭集 Z，令 $U=X\setminus Z$。在 X 内取 c 枚 $L^d$ 的截面，中央共同零集为 Z 与一份剩余分量 Y 的并，令 $Y^\circ=Y\setminus Z$。假设在 U 内它们正则地切出光滑 $Y^\circ$。

**引理。** 若
$$
         H^c_Z(X,L^{-(c-2)d})=0,\qquad
         H^{c+1}_Z(X,L^{-(c-1)d})=0,                              \tag{1}
$$
则限制
$$
                  H^0(X,L^d)\longrightarrow H^0(Y^\circ,L^d)
$$
满射。这里右侧允许在 Y 与 Z 的交上有**任意阶**极点。

证明用 U 上完全交理想的 Koszul 消解，扭以 $L^d$。令 $B_j$ 是其中第 j 项的像，$1\le j\le c$，则
$$
 B_1=\mathcal I_{Y^\circ/U}L^d,\quad B_c=L^{-(c-1)d}|_U,\qquad
 0\to B_{j+1}\to \big(L^{-(j-1)d}|_U\big)^{\binom cj}
                         \to B_j\to0 .
$$

因 X 光滑，余维给 $H^i_Z(X,L^a)=0$ 对一切 $i<c$ 成立。对 $1\le j\le c-2$，由局部化知
$$
                   H^j(U,L^{-(j-1)d})=0 .
$$
最后两步 $j=c-1,c$ 的同样消失分别由 (1) 保证。因此
$$
 H^1(U,B_1)\hookrightarrow H^2(U,B_2)\hookrightarrow\cdots
                \hookrightarrow H^c(U,B_c)=0 .
$$
于是 U 上的全局截面限制到 $Y^\circ$ 满射。而 U 上的线丛截面全都来自 X，因为 Z 余维至少二。证毕。

在满足[187](./187-trace.md)其余几何条件时，(1) 就迫使任意有效主动分支在 Y 泛点至少有一份分歧。证明只需把该篇中所有 $a_j$ 经本引理延拓到 X，便与其第一、二节的扣除矛盾。为了用于不同维数与不同匹配，只需在相应维数重用[186](./186-graphs.md)及局部化论证，并分别检查所需的原始支撑障碍。
