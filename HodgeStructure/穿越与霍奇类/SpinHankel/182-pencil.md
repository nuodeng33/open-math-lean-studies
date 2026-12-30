# 182　指定全部方向和重数，同时把固定二陈数降低一整档

本篇独立于前面的 K3 判据。使用[平面丛问题](../KummerInput/180-testing.md)与[固定整 K 类的构造](../KummerInput/184-same-k.md)的记号。给定任意二元 n 次齐次式 P，$n\ge2$，允许任意重数。下面在同一整 K 类中使中央正线的极大形式延拓理想精确为 $(P)$，所需
$$
               c_2(E)=n(n+1)-1,\qquad
 [E]=[\mathcal O(-1)]+[\mathcal O(1-n)]+[\mathcal O(-n)]
                              -[\mathcal O(-2n)] .                 \tag{1}
$$
这比固定为 $(n+1)^2-1$ 少 $n+1$。未主张统一实现的最小值。

## 一　把一个实际根集中到最高次

选 P 的任意一个一次因子，换坐标记为 v。写
$$
              P=v^m R,\quad R(1,0)\ne0,\quad 1\le m\le n .
$$
取
$$
              Q=v^n u^{m-1}R,\qquad d=\deg Q=2n-1 .
$$
则 $P\mid Q$，且 Q 在 $v=0$ 的重数**恰为 n**。取 $n-1$ 次微分算子
$$
               \partial_u^{n-1-j}\partial_v^j,\qquad 0\le j\le n-1 .
$$
它们作用在 Q 上得到的 n 个 n 次式，最低 v 次数分别为 $n-j$，系数非零，由 $u^{n-1}v^n$ 一项给出。因此它们恰张成 $v\mathbb C[u,v]_{n-1}$。

特别存在 $n-1$ 次齐次 g 使 $g(\partial_u,\partial_v)Q=P$。同时 Q 的 apolar 理想在 $n-1$ 次没有非零元，而 $x^n$ 一定在理想中。由[第 182 份的二元对偶代数计算](../KummerInput/182-apolar.md)，理想两生成式的次数为 $n,n+1$。可取生成式为 $a=x^n$ 与某个 b，并有 $b(0,1)\ne0$。

## 二　保持整个低阶理想

取两项消解
$$
 0\to\mathcal O(-2n)
   \xrightarrow{(z^{2n-1}+z^ng(x,y),-b,a)}
       \mathcal O(-1)\oplus\mathcal O(1-n)\oplus\mathcal O(-n)
      \to E\to0 .
$$
三枚截面无共同零点，三份中间线丛均负，故 E 是稳定秩二向量丛，行列式平凡。其 K 类与二陈数如 (1)。沿 $z=0$ 得中央分解 $\mathcal O(-1)\oplus\mathcal O(1)$。按[第 184 份](../KummerInput/184-same-k.md)同样的两次扭转与余数配对，极大形式延拓理想由下式生成
$$
 \lambda\big((1+g)/(1+ux+vy)\big)
     =(-1)^{2n-1}(2n-1)!\,Q+(-1)^n n!\,P .
$$

这里 $\lambda(f)=(f(\partial)Q)(0)$。因 $Q/P$ 为正次数齐次式，右边是 P 乘一个原点单位。这保持全部重数。换回原坐标，所有消解均落在同一仿射映射空间中 a、b 无共同射影零点的开部。允许 a 取任意非零一次式的 n 次幂也仍为一个不可约参数族。

若只需处理全部有重数至少 m 的 n 次式，可把 m 固定，选择一个具有该重数下界的因子 v，取 $Q=v^n(P/v^m)$。要求实重数恰为 m 时，上段同理得两生成式次数 $n-m+1,n+1$，统一实现代价为 $(n-m+1)(n+1)-1$，其中 $1\le m<n$。如果只知道至少 m 而不知是否恰为 m，可另选
$$
                     Q=v^n u^{m'-m}(P/v^{m'})
$$
其中 $m'$ 是实际重数。仍有相同的两生成式次数，且 $n-m$ 次导数张成 $v^m\mathbb C[u,v]_{n-m}$。因此在指定重数下界时该改进同样有效。
