# 临界外一阶，两条移位链已经覆盖所有中间块

**工作手证。** 沿主册 1331、1347–1349。取 $m\ge4$，$a=m+1$，在 $X[t]/t^m$ 上取实际丛和实际自同态，要求 $U^a=0$。事先指定每一点的约化 Jordan 块都**只取一种**长度 $k$，满足
$$
                   2\le k\le a-2.
$$
则任意整列允许的正阶插入迹 $\sum_{j=1}^{m-1}t^j e_j$，$e_j\in V$，均可同时取到。总重数不限。沿[端点表](./endpoint-second.md)的比例约定，若同时指定若干种长度且可按同一正整数倍放大，只要有一种上述长度就仍适用。

主册 1349 第二节排除了单条首一链。此处仍坚持 $A=L^d$，但将两条链的首一关系放在同一张矩阵里，且两条链在非对角位置按相反方向移位。不能先单独分解两个标量关系再拼接。

## 1　两份有移位的多项式矩阵

先取 $2\le k\le m/2$。令 $\zeta$ 为本原 $m$ 次单位根，取
$$
 f(x)=\prod_{i=0}^{2k-2}(1-\zeta^i x),\quad
 g(x)=\prod_{i=2k-1}^{m-1}(1-\zeta^i x),\quad
 r(x)=f(x)\bmod x^k
$$
并取余式次数小于 $k$。有 $fg=1-x^m$，$f_1=[x]f\ne0$，因为 $1\le2k-1<m$。记

$$
 P=\begin{pmatrix} r &(r-f)/x^{k-1}\\ x^{k-1}&1\end{pmatrix},
 \qquad Q=g\operatorname{adj}P .
$$
两张表在 $x=0$ 同为单位阵，且
$$
           PQ=QP=(1-x^m) I_2,\qquad
        \operatorname{tr}P_1=f_1,\quad \operatorname{tr}Q_1=-f_1.
$$
因 $\deg g=m-2k+1$，逐位置有次数界
$$
 \deg P\le\begin{pmatrix} k-1&k\\k-1&k-1\end{pmatrix},
 \qquad
 \deg Q\le\begin{pmatrix} a-k-1&a-k\\a-k-1&a-k-1\end{pmatrix}.
$$
当 $2k=a$ 时，$m=2k-1$，$k\ge3$。上一组 $f$ 将取齐全部单位根，导致 $f_1=0$。采用主线给出的修正。先取两枚不同的 $m$ 次单位根 $\alpha,\beta$，令
$$
 h_1=1-\alpha x,\quad h_2=1-\beta x,\quad
 G=(1-x^m)/(h_1h_2),\quad R=G\bmod x^{k-1}.
$$
取
$$
 P'=\begin{pmatrix}R&(R-G)/x^{k-2}\\ x^{k-2}&1\end{pmatrix},
       \qquad P=h_1P',\qquad Q=h_2\operatorname{adj}P'.
$$
有 $\deg G=2k-3$，$\det P'=G$。因 $k\ge3$，两张表在零点仍是单位阵。$P'$ 的两项对角和左下角次数均至多 $k-2$，右上角次数至多 $k-1$，故 $P,Q$ 正好满足上方相同的逐位置界和乘积恒等式。又
$$
    \operatorname{tr}P_1=[x]\left(h_1^2G\right)=\beta-\alpha\ne0,\qquad
    \operatorname{tr}Q_1=-\operatorname{tr}P_1 .
$$
此处两种构造只需共同使用 $\operatorname{tr}P_1\ne0$。

取 $d=2m$，$w_1=0,w_2=m$，令 $x=\tau z^{-(d+1)}$。在 $\mathbb C[\tau]/\tau^m$ 上取
$$
       F_{ij}=z^{dk+w_j-w_i}P_{ij}(x),\qquad
       H_{ij}=z^{d(a-k)+w_j-w_i}Q_{ij}(x).
$$
两式均为 $z$ 的多项式。写 $b=k$ 或 $a-k$，最大次项中的 $z$ 指数在右上角至少为 $m-b\ge0$，其它位置至少为 $d-m-(b-1)>0$。每一项含 $\tau$ 的项指数都严格小于 $db$，因 $w_j-w_i\le m<d+1$。故它们分别以 $z^{dk}I_2$、$z^{d(a-k)}I_2$ 为首项。在 $z$ 可逆处直接乘验，回到多项式环仍有
$$
                  FH=HF=z^{ad}I_2 .
$$

## 2　链首一次读数

同时处理两种选择，$(B,b,T)$ 表示 $(F,k,P)$ 或 $(H,a-k,Q)$。列向量余核
$$
                 M=\operatorname{coker} B
$$
在 $\mathbb C[\tau]/\tau^m$ 上以 $z^h e_i$ 为自由基，$0\le h<db$，$i=1,2$。生成由首一降幂得出，独立性由任一非零列向量乘 $B$ 后次数增加恰 $db$ 得出。记 $L$ 为乘 $z$，$A=L^d$。因 $z^{ad}M=0$，有 $A^a=0$。约化 $W=L(0)$ 为两条长 $db$ 链，$A(0)=W^d$ 恰给 $2d$ 条长 $b$ 链。

记 $L_1=[\tau]L$。仅在链末有非零项，具体为
$$
        L_1(z^{db-1}e_j)
              =-\sum_i (T_1)_{ij} z^{db-d-1+w_j-w_i} e_i .
$$
求 $\operatorname{tr}(L_1 W^d)$ 时只读每条链自己的 $z^{db-d-1}e_j$。由循环取迹，
$$
      \boxed{\quad
       \operatorname{tr}\big(A'(0)W\big)
        =d\operatorname{tr}(L_1 W^d)=-d\operatorname{tr}T_1\ne0 .
                \quad}
$$
主册 1347 的两变量代入遂给整张表。对 $2k>a$ 的内块，改用 $a-k$ 作为第一节的参数，再取 $H$ 即可。若指定比例，可将给定比例同时放大到容纳当前全部块，再加零读数的常值块补齐各项。

## 3　精确链数与首项结算

对 $m\ge4,a=m+1$ 和任一内块，若采用 $A=L^d$，测量为 $\operatorname{tr}(A'(0)L(0))$，同时要求 $A(0)$ 纯长 $k$，则 $L(0)$ 所需的最少 Jordan 链数恰为**二**，与 $m,k$ 无关。上界由前两节。一条链时 $L$ 必有循环向量，因在约化层取循环向量后任意提升即得一组基。故 $L$ 必是首一关系 $f$ 的乘法表，且 $z^{ad}$ 在商环中为零，给首一补因子。主册 1349 第二节排除该关系的指定一次项。与前节同算，该项乘 $-d$ 就是要求的迹，得下界。此处测量量词固定为上述两矩阵模型，不是对所有丛的秩下界。

组合[第三层端点排除](./endpoint-second.md)和该稿第 4 节，$m\ge4,a=m+1$ 所有固定比例表现在皆已给出整列精确像。只含满长时是零，非空短块表仅含 $1,a-1$ 时是 $A^p_{\mathbb C}\oplus V^{m-2}$，含任何内块时是 $V^{m-1}$。特别，$m=3,a=4$ 时[纯二块](./pure-four.md)的首项限制不会延续到更高的正中块长。后者在临界外只多一步就能承载全部 $V$，包括那些尚未证明代数的方向。
