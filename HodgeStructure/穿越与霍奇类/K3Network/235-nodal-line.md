# 正负一次任意幂等都来自同一条节点曲线上的一份线丛

此页给出一份直接的正向实现。场取 $\mathbb C$，但 $R$ 可为任意交换复代数。只用一条固定的仿射节点曲线
$$
 \mathcal N=\operatorname{Spec}D,\qquad
 D=\mathbb C[\lambda,z]/(z^2-\lambda z+\lambda^3)
          =\{f(u)\in\mathbb C[u]: f(0)=f(1)\},\qquad
        \lambda=u(1-u),\quad z=u\lambda.                           \tag{1}
$$
最后等号由 $\mathbb C[u]=\mathbb C[\lambda]\oplus u\mathbb C[\lambda]$ 得到。$T$ 为独立的可逆变量，$D_T=D[T,T^{-1}]$。置
$$
        \mathcal L_T=\{l\in\mathbb C[T,T^{-1}][u]:l(1)=T l(0)\},
$$
在 $D_T$ 上为一份可逆模，见第二节。

**手证定理。** 任给 $R$ 上有限自由模 $V$ 及三个自同态 $a,b,c$，使
$$
            e(T)=a/T+b+cT,\qquad e(T)^2=e(T).
$$
在 $V_0=e(1)V$ 上取两个相互交换的算子
$$
          L=ac+ca,\qquad Z=bac+(1-b)ca                           \tag{2}
$$
的限制。它们满足 $Z^2=LZ-L^3$，因此按 (1) 使 $V_0$ 成为 $D$ 模。则有一份实际同构
$$
        \boxed{\quad \operatorname{im}e(T)
           \simeq\mathcal L_T\otimes_{D_T} V_0[T,T^{-1}] .\quad}     \tag{3}
$$
这里 $V_0$ 只要求对 $R$ 投射，不要求对 $D$ 平坦。等式先于取 $K_0$，没有用有理化或加大直和。

## 一　自由三个字母的实际矩阵模型

令 $\Lambda$ 是三个非交换生成元 $a,b,c$ 的复代数，只施加幂等条件的五个系数关系
$$
           a^2=c^2=0,\quad ab+ba=a,\quad cb+bc=c,\quad ac+ca=b-b^2 .
$$
则它在 $M_2(\mathbb C[u])$ 里有如下忠实表示
$$
             a=E_{12},\quad c=\lambda E_{21},\quad
                             b=\operatorname{diag}(u,1-u).
$$
确实，先把 $b$ 向左移。$b-b^2$ 中心，$aca=(b-b^2)a$，$cac=(b-b^2)c$，故可以将一切字写为
$$
 f(b)+g(b)a+h(b)c+k(b)ac
        \longmapsto \begin{pmatrix}
                f(u)+\lambda k(u)&g(u)\\
                \lambda h(1-u)&f(1-u)
                     \end{pmatrix}.
$$
从右下、右上、左下、左上依次恢复四个多项式，证明忠实。同时其像恰为在 $u=0,1$ 都上三角、且两处对角元**对调**的矩阵。张量 $\mathbb C[T,T^{-1}]$ 后同样。式 (2) 在此模型中恰为 $\lambda I_2,zI_2$。所以对任一表示，它们与三枚算子同时交换并满足所述关系。

在此模型中写
$$
  v_T=\binom{1}{(1-u)T},\qquad w_T=(u,T^{-1}),\qquad e(T)=v_Tw_T .
$$
有 $w_Tv_T=1$。对 $l\in\mathcal L_T$、$m\in\mathcal L_{T^{-1}}$，矩阵
$$
            A(l)=l\,v_Tw_1,\qquad B(m)=m\,v_1w_T
$$
都属于 $\Lambda[T,T^{-1}]$。例如第一枚在零点的两个对角元为 $0,Tl(0)$，在一点为 $l(1),0$，下三角项含 $\lambda$。第二枚同理。因此它们能在原来的 $V[T,T^{-1}]$ 上作用，不需要任何归一化参数 $u$ 的提升。并且
$$
 \begin{gathered}
        e(T)A(l)e(1)=A(l),\qquad e(1)B(m)e(T)=B(m),\\
        A(l)B(m)=lm\, e(T),\qquad B(m)A(l)=lm\,e(1).
 \end{gathered}                                                    \tag{4}
$$
用表示中实际乘积即可，$lm\in D_T$ 为中心元。

## 二　两个生成元和不需除以 $L$ 的公式

写 $h=T-1,\ d=h^2/T$。取
$$
 \begin{array}{ll}
      l_1=1+h u,&l_2=h\lambda,\\
      m_1=(1+(T^{-1}-1)u)(1-d\lambda),&
      m_2=h^3 T^{-2}\lambda .
 \end{array}
$$
各列的 $l_i$ 属于 $\mathcal L_T$，$m_i$ 属于 $\mathcal L_{T^{-1}}$。因
$$
          (1+h u)(1+(T^{-1}-1)u)=1+d\lambda,
             \qquad l_1m_1+l_2m_2=1 ,
$$
这两模互为逆线丛。具体地，乘积映到 $D_T$ 的逆在一处取 $\sum l_i\otimes m_i$，在初等张量上相互复合用 $m_i l\in D_T$ 即可。

由 (4)，所求 (3) 可用 $l\otimes v\mapsto A(l)v$ 实现，逆为 $x\mapsto\sum_i l_i\otimes B(m_i)x$。这里 $l\mapsto A(l)$ 及 $m\mapsto B(m)$ 都对 $D_T$ 线性。

反过来，取任意有限投射 $R$ 模 $V_0$ 与满足 (1) 关系的交换对 $L,Z$，就能构造式 (3) 的右端。它是 $V_0[T,T^{-1}]$ 两份直和上以下幂等的像
$$
 \mathcal P(T)=\big(m_i l_j\big)_{i,j=1}^2
 =\begin{pmatrix}
       1-d^2 L^2 & h(1-dL)\big(L+(T^{-1}-1)Z\big)\\
       h^3T^{-2}(L+hZ)& d^2L^2
   \end{pmatrix}.                                                 \tag{5}
$$
系数只有 $T^{-2},\ldots,T^2$，$\mathcal P(1)=\operatorname{diag}(1,0)$。公式不要求 $L$ 有逆。若恰有 $R$ 线性算子 $U$ 使 $U(1-U)=L,\ UL=Z$，则 (1) 的作用已延伸至 $\mathbb C[u]$，而线丛在正规化上平凡，故 (3) 右端为 $V_0[T,T^{-1}]$。平凡化也可将 $l_i,m_i$ 直接在 $U$ 处取值，这给 (5) 的行列分解。

综上，从三枚不交换算子变到一对交换算子时保留了整个实际投射模。变回一对任意交换算子的通用检验只需 (5)。在换回时允许正负二次，不能把 (5) 的次数直接写为正负一次。
