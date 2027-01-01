# 同用两种端点块时，只要其中一种只有一份就仍然代数

沿主册 1343–1346。$a\ge3$，$X$ 光滑连通复射影，$R$ 是 $X[t]/t^2$ 上实际丛，$U$ 是整层满足 $U^a=0$ 的自同态。约化 $n=U\bmod t$ 在全部闭点有同样的块表，块长只许 $1,a-1,a$。写长一和长 $a-1$ 的块数分别为 $d,e$，最后一种长 $a$ 的块数任意。

**工作手证。** 若
$$
                          \min(d,e)\le 1 ,
$$
则 $[t]C_p(R,U)$ 在复代数类张成内。于是若希望保留超出复代数张成的读数，**两份端点重数必须各至少二**，即使允许另一端任意高秩、任意复杂的粘合。更具体地，若 $\min(d,e)=1$，则在一份光滑射影双有理修改后，除子乘积外至多还需一枚秩不超过 $\max(d,e)$ 的原簇丛及其全纯自同态的普通插入迹；最后可用广义特征子丛的普通陈特征推回。

这里固定了端点的实际重数。主册 1346 的比例表允许同时放大，所以两结论相容。对极一般双平面 $S^{21}$ 的有理行列式，若能把任一端点压至一份并保留读数，即得到真正有理代数循环。此页未证明可以作此压缩。

## 1　两端对称的代数

一端为零已由主册 1346。设一端重数为一，令它的重数丛为 $L$，另一端的为 $H$。以下不规定哪端叫 $L$。用主册 1343 的光滑分裂和交换代数商 $\mathcal C/\mathcal B$。在该商内，只余两份对角代数和两种箭头
$$
        \operatorname{End}L,\quad\operatorname{End}H,\quad
        \operatorname{Hom}(H,L),\quad\operatorname{Hom}(L,H).
$$
对角乘法和左右作用照常，两份非对角箭头的任何乘积为零。确实长块到短块先取常数项，反向送到 $u^{a-2}$；一种合成原本为零，另一种在长块的正次幂内，故在商中也为零。所有经过长 $a$ 块的项同样为零。

将 $\bar\partial_E$ 写进这个商，沿两份重数丛留各自 $\bar\partial_L,\bar\partial_H$，另有两份非对角 $(0,1)$ 形式
$$
               u:H\to L,\qquad v:L\to H .
$$
由可积性，$\bar\partial u=\bar\partial v=0$。把主册 1343 的全纯对偶取值写成四份光滑系数
$$
   d_0\in\operatorname{End} L,\qquad D\in\operatorname{End}H,\qquad
                A:L\to H,\qquad B:H\to L .
$$
在商矩阵 $\left(\begin{smallmatrix}x&y\\z&w\end{smallmatrix}\right)$ 上的取值为
$\operatorname{tr}(d_0x)+\operatorname{tr}(Dw)+\operatorname{tr}(Ay)+\operatorname{tr}(Bz)$。
对偶的全纯方程逐项给
$$
 \bar\partial A=\bar\partial B=0,\qquad
 \bar\partial D=A u-v B,\qquad
 \bar\partial d_0=Bv-u A .                                         \tag{1}
$$
这是在对偶上用交换子作用。不能把对偶系数当成商代数里的一个普通全纯元，否则会误删 (1) 的两项修正。

对两份重数丛取 $(1,0)$ 联络，再沿各链重复，得主册 1343 的代表。可按下文新增旗分次各取 Chern 联络后直和。曲率在商中的四份是 $F_L,F_H,\nabla u,\nabla v$。故在所读的 $p!$ 倍中，除
$\operatorname{tr}(d_0F_L^p)+\operatorname{tr}(D F_H^p)$ 外，恰有
$$
      \sum_{i+j=p-1}
        \big(\operatorname{tr}(A F_L^i\wedge\nabla u\, F_H^j)
       +\operatorname{tr}(B F_H^i\wedge\nabla v\, F_L^j)\big) .          \tag{2}
$$
其中两项共用求和。由于非对角箭头的乘积在商中为零，无同一路径第二次跨越两端的项。

## 2　用唯一的一枚线丛把全部读数分开

式 (1) 恰好给出[约化箭头泛秩一](./rank-one-reader.md)第 2、3 节所需的中间箭头方程。这里两端 $M=L$，闭链的最后一枚 $f$ 取恒等。简述其操作。

从 $A$ 的泛像开始，在修改上取线子丛 $H_1$。只要已构造的 $H_i$ 仍被 $B$ 杀掉，$D$ 就给出全纯箭头
$$
                   H_i/H_{i-1}\to H/H_i
$$
因为 (1) 右侧在此商中为零。逐次取非零泛像。若到达被 $D$ 保持的 $H_s\subseteq\ker B$，再从 $J_0=H,\ J_1=\ker_{\rm gen} B$ 反向取旗，按 $J_i\to J_{i-1}/J_i$ 的泛核递降，直到被 $D$ 保持的 $J_t$。零箭头允许该侧链为空。每次均按全纯箭头泛像或泛核在旗丛作图闭包及光滑射影解消。所有分次除 $V=J_t/H_s$ 外都是线丛。$V$ 上 $D$ 的诱导箭头全纯。

若第一次 $B H_i\ne0$，则
$$
            L\to H_1\to\cdots\to H_i/H_{i-1}\to L
$$
合成为非零常数，逐项皆同构。可选光滑 $\xi:L\to H$ 改变分裂，使
$$
             D'=D-\xi B,\quad d'_0=d_0+B\xi,\quad
                    v'=v+\bar\partial\xi,\quad u'=u .
$$
这是在商中用下三角 $1+\xi$ 换基。实际可把 $\xi$ 提为对应短长链之间的固定幂次箭头，该箭头自身平方零，故这一步也能在真正的交换丛中作。取 $\xi$ 消去 $D H_i\to H/H_i$ 后，(1) 迫使 $v'(L)\subset H_i$。在 $\ker B$ 内取 $H_i$ 的光滑补，记 $V=H/H_i$。此时 $D'$ 在 $V$ 上的对角块全纯，证明同引用稿第 3 节。

## 3　逐箭头算出普通循环

现在沿这些丛分次分别取 Chern 联络直和。$F_H$ 上三角，$D$ 的严格下三角只有相邻线丛箭头。每一枚这类箭头都全纯，反向的 $(0,1)$ 系数都是 $\bar\partial$ 闭。另有式 (2) 中来自 $A,B$ 的两项。

因 $A$ 进入 $H_1$，$F_H^j A$ 只用 $H_1$ 的对角幂。故第一项只需 $u|_{H_1}$，即一份闭的反向形式。若两链未相遇，$B$ 只从 $H/J_1$ 出发，故 $BF_H^i$ 只用最后一份线丛的对角幂，第二项接 $v$ 在该商的投影。若两链相遇，则 $v$ 落在 $H_i$，$\nabla v$ 仍落在其中。$F_H$ 保持该子丛，$B$ 在 $H_i$ 上只看最后一个商 $H_i/H_{i-1}$，故仍是单一的线丛配对。

因此除 $V$ 上的一枚全纯插入外，所有项都是线丛上的对角读数与全纯箭头 $s:L_i\to L_j$ 配反向闭形式 $\gamma_s$ 的读数。此时 $L$ 本身在各条路径的首尾只计**一次**。式 (1) 及 $D$ 的各块对角式给每一顶点的
$$
                 \bar\partial A_j=
                       \sum_{\operatorname{head}(s)=j}s\gamma_s
                         -\sum_{\operatorname{tail}(s)=j}s\gamma_s ,
$$
其中 $A_j$ 指相应的对角系数。逐条用[线丛分裂的积分公式](./split-lines.md)即得修改上的除子乘积，另加 $V$ 的广义特征子丛的陈特征。沿修改推回，得所述结论。
