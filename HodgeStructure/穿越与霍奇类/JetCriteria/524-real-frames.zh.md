# 524　从两张图同时恢复四组交会的坐标与标记

沿[第 522 页](./522-real-corners.zh.md)及[第 523 页](./523-real-second.zh.md)。固定 $i<j$，同一对有四个实际闭子簇
$$
                         D,\ D',\ \bar D',\ \bar D .
$$
每个与 $M$ 的交都是同一张 $S$。定义
$$
  K_{i;j}= I(D)\cap I(D'),\qquad K_{j;i}=I(D)\cap I(\bar D'),\qquad
  J_{i;j}=K_{i;j}+\bar K_{i;j},\qquad J_{j;i}=K_{j;i}+\bar K_{j;i}.       \tag{1}
$$
这是全局定义，故每个理想的实零集**恰好**是 $S$。不同对的一切这些闭集可在缩小 $U$ 后互不相交，因各对实交已经不交。以下等式在每个 $s\in S$ 的局部环内陈述。

## 一　四块方程的实际选择

由 $W\subset D'$，
$$
               I(D')\ \subset\ (A_i,\bar A_j)+(\bar A_i)(A_j).
$$
左边的微分张成 $dA_i,d\bar A_j$ 的空间。取 $2q$ 枚微分独立的生成元，上式中 $A_i,\bar A_j$ 的系数矩阵在点上可逆，乘以逆矩阵后有
$$
              B_i=A_i+R_i,\qquad \bar B_j=\bar A_j+R_j,\qquad
                    R_i,R_j\in\big((\bar A_i)(A_j)\big)^{\oplus q}.
$$
于是可用下表，其中每格表示完整理想：
$$
 \begin{array}{c|cccc}
       &D&D'&\bar D'&\bar D\\\hline
     & (B_i,B_j)&(B_i,\bar B_j)&(\bar B_i,B_j)&(\bar B_i,\bar B_j).
 \end{array}                                                            \tag{2}
$$
确实 $B_i$ 自动属 $I(D)$，$\bar B_j$ 属 $I(\bar D)$，共轭后亦然。各组仍一阶独立，故生成由 Nakayama 得到。另有
$$
                 L_i^o:=(B_i,\bar B_i)=(A_i,\bar A_i)
$$
及 $j$ 的同式，因修正项都在原自交理想乘极大理想中。取任一有序对，令 $P_j=(B_j)(\bar B_j)$ 为**两个理想之积**，则
$$
                 K_{i;j}=(B_i)+P_j,\qquad J_{i;j}=L_i^o+P_j .             \tag{3}
$$
这是独立坐标块的单项式理想交，不以根理想代替原理想。$B_i$ 只须逐点局部可选，且 $dB_i=dA_i$ 于 $S$。不要求在整张 $M$ 以一组方程定义 (2)。

## 二　同一位置的标记

对第 $i$ 个位置，在 $D$ 上用原来的 $(p_i^o,h_i^o)$，在 $D'$ 上用 $\theta'$ 的第一枚标记。对第 $j$ 个位置，在 $D$ 上用原来的 $(p_j^o,h_j^o)$，在 $\bar D'$ 上用 $\theta'$ 的第二枚标记的共轭。在每个位置上，两种相交处标记在概形上相等。以 $i$ 为例，
$$
              I(D)+I(D')=(B_i,B_j,\bar B_j)=I(L).
$$
末等式可用第 522 页 (3)，修正项均在 $I(L)$ 内，且微分给同一组法向。在 $L$ 上有 $\theta'=\phi$。对 $j$ 取 $\bar R$ 同理。

还需要 $D'$ 在另一份三交上也保留第一枚标记。由
$$
              I(\bar D)+I(D')=(B_i,\bar B_i,\bar B_j)=I(R)
$$
以及 $\theta'|_R=\phi$ 即得。故第 $i$ 个位置在自交 $L_i^o$ 再加 $(B_j)$ 或 $(\bar B_j)$ 的两种情形下都精确读到 $(p_i^o,h_i^o)$。第 $j$ 个位置相同。这里均可缩小到含 $M$ 的仿射开部以去掉实交以外的坏点。后面只需把每位置自己的标记分别接起，不要求 $i$ 的标记与 $j$ 的标记本身相等。
