# 常表中确实需要辅助位置

在 [247](./247-static-completion.md) 中采用 [239](./239-fixed-parameter.md) 的横截参数，任取 $k>0$。以下证明无论 $k$ 多大，都不能取 $a=0$。这只排除无辅助位置的**零一谱**判定，未排除 246 里较宽松的最高系数检验。

设反有 $M=U_k+\lambda E$ 仅具零一谱。$\operatorname{tr}U_k=s/2$，因为两枚根之和一，$P$ 秩为一半。$M$ 的迹在每个连通分量为整数，到每个标点因 $\lambda$ 消失而为 $s/2$，故恒为 $s/2$。由 $\lambda$ 为非零因子得 $\operatorname{tr}E=0$。

置
$$
      N=(2(DK)_{\rm even}-\lambda I)^{\oplus k},
               \qquad U_k=(I+wN/\lambda)/2 .
$$
从 $U_k^2-U_k=-\lambda I$ 及 $\operatorname{tr}(M^2-M)=0$ 得到正则函数等式
$$
                 w\operatorname{tr}(N E)+\lambda^2\operatorname{tr}(E^2)
                                             =s\lambda .            \tag{1}
$$
在任一标点处，环境的全部 $174$ 个切向都是节点的 Zariski 切向。沿 $dv=v'$ 的那枚切向取微分，得到
$$
               d\lambda=2c,\qquad dD=K,\qquad dN=0,
$$
其中各项均在标点取值，$c=q(v')$ 是 239 选好的单位。因为 $v$ 在标点消失，配对式微分只剩与 $v'$ 的双线性配对，而 $(DK)'=K^2=cI$。又 $N$ 在标点为零，故 (1) 的左边微分零，右边 $2sc\ne0$，矛盾。

若保留其它块，(1) 左边还需加
$$
                     2\lambda\operatorname{tr}(FG)
                         +\operatorname{tr}(H^2-H).
$$
所以沿同一切向，令 $H'$ 表示 $H$ 的微分，还必须满足
$$
         4c\operatorname{tr}(FG)+\operatorname{tr}((2H-I)H')=2sc .
$$
这是一条具体可解的首阶条件，并未说明正数个辅助位置也不可能。特别，判定常表存在不能仅看 $\lambda$ 可逆的射影谱，在原节点上一阶仍然重要。

## 辅助位置任意多时也不能取半单阵

若 247 式 (2) 的 $M$ 可在各分式域代数闭包上对角化，则必须 $M^2=M$。此时块关系给
$$
          (U_k+\lambda E)F+FH=F,\qquad
          G(U_k+\lambda E)+HG=G.
$$
分别乘以 $\lambda$ 后求微分。沿 $\lambda$ 的一阶核内的方向 $dv=u$，取 $u$ 与 $v'$ 正交，且 $q(u)\ne0$。可取这样的向量，因为 $v'$ 非迷向，正交补非退化。$dN$ 是 $2D(u)K$ 在偶次的重复块，为可逆阵，因两个因子都在全外代数上可逆且乘积保奇偶。因此上两式给
$$
                        F(0)=0,\qquad G(0)=0 ,
$$
其中零表示所选标点。

但左上块还要求
$$
            w(NE+EN)+2\lambda^2 E^2 +2\lambda FG=2\lambda I .
$$
再沿 $dv=v'$ 求一次微分，左侧为零，右侧是 $4c I$，矛盾。因此无论辅助位置及重复倍数如何，若最终能补齐常表，其分式域上至少有一枚非平凡 Jordan 块。事实上此论证在每个连通分量分别有效。
